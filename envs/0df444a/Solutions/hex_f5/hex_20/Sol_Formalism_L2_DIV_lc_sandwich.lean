-- Prove2me | solution 1 for Formalism.L2.DIV.lc_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:27:54.817288+00:00
-- url     : https://prove2.me/submissions/1c168250-4017-42fb-91fe-867be2e57cf6

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_4b.hex_36.Def_Lemmata_GeneralBFactSecondBisAlt_Imports
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Theorems.hex_a3.hex_db.Thm_Formalism_L2_DIV_lc_mem_one_iff
import Theorems.hex_16.hex_d6.Thm_Formalism_L2_DIV_lc_mem_colLat_one
import Theorems.hex_3e.hex_68.Thm_Formalism_L2_DIV_lc_exists_smul_mem
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.L2.Col
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace Formalism.L2.DIV
theorem _root_.solution (M : Submodule (𝓞 K) (Fin n → K)) (hM : Submodule.IsLattice K M) :
    ∃ d : 𝓞 K, d ≠ 0 ∧ (∀ x ∈ M, d • x ∈ colLat (1 : GL (Fin n) K)) ∧
      (∀ x ∈ colLat (1 : GL (Fin n) K), d • x ∈ M) := by
  classical

  obtain ⟨S, hS⟩ := hM.fg
  obtain ⟨d1, hd1⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (𝓞 K))
    (S.biUnion fun x => Finset.univ.image fun a : Fin n => x a)
  have h1 : ∀ x ∈ M, (d1 : 𝓞 K) • x ∈ colLat (1 : GL (Fin n) K) := by
    intro x hx
    rw [← hS] at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rw [lc_mem_colLat_one]
      intro a
      obtain ⟨r, hr⟩ := hd1 (y a) (Finset.mem_biUnion.2 ⟨y, hy, Finset.mem_image.2 ⟨a, Finset.mem_univ _, rfl⟩⟩)
      exact (lc_mem_one_iff _).2 ⟨r, hr⟩
    | zero => rw [smul_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [smul_add]; exact add_mem hy hz
    | smul r y _ hy => rw [smul_comm]; exact Submodule.smul_mem _ r hy

  have h2 : ∀ j : Fin n, ∃ d : 𝓞 K, d ≠ 0 ∧
      d • (fun a : Fin n => ((1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) a j) ∈ M := fun j =>
    lc_exists_smul_mem M (by rw [hM.span_eq_top]; trivial)
  choose e he hem using h2
  have h3 : ∀ x ∈ colLat (1 : GL (Fin n) K), (∏ j, e j) • x ∈ M := by
    intro x hx
    unfold colLat at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      rw [← Finset.mul_prod_erase Finset.univ e (Finset.mem_univ j), mul_comm, mul_smul]
      exact M.smul_mem _ (hem j)
    | zero => rw [smul_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [smul_add]; exact add_mem hy hz
    | smul r y _ hy => rw [smul_comm]; exact Submodule.smul_mem _ r hy
  refine ⟨d1 * ∏ j, e j, mul_ne_zero (nonZeroDivisors.ne_zero d1.2) (Finset.prod_ne_zero_iff.2 fun j _ => he j), ?_, ?_⟩
  · intro x hx
    rw [mul_comm, mul_smul]
    exact Submodule.smul_mem _ _ (h1 x hx)
  · intro x hx
    rw [mul_smul]
    exact M.smul_mem _ (h3 x hx)
end Formalism.L2.DIV
