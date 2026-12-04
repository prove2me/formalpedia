-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT.psi_mem_U_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:39:08.557502+00:00
-- url     : https://prove2.me/submissions/d156ad8c-e353-4219-b6f0-96a91ea77f81

import Definitions.hex_0e.hex_42.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTSpan
import Definitions.hex_12.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTMain
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_3b.hex_28.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_LT_psi_rat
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
noncomputable section
open NumberField Matrix Module
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT
theorem _root_.solution (S : HSpace E) (M : Model S) (L : Submodule (𝓞 E) S.V) {ι : Type} [Fintype ι] [DecidableEq ι]
    (e : Basis ι ℤ L) (hL : Submodule.IsLattice E L) (v : S.V) : psi M v ∈ UU M L e := by
  have key : ∀ v ∈ Submodule.span E (L : Set S.V), ∀ c : E, psi M (c • v) ∈ UU M L e := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
        intro c
        have halg : IsAlgebraic ℤ c :=
          (IsFractionRing.isAlgebraic_iff ℤ ℚ E).2 (Algebra.IsAlgebraic.isAlgebraic c)
        obtain ⟨y, hy0, hyi⟩ := halg.exists_integral_multiple
        set w : 𝓞 E := ⟨y • c, hyi⟩ with hw
        have hwx : w • x ∈ L := L.smul_mem w hx
        have h1 := psi_mem_U S M L e _ hwx
        have hwE : (w : E) = (y : E) * c := by
          rw [hw]
          show y • c = (y : E) * c
          rw [zsmul_eq_mul]
        have h2 : c • x = (((1 / (y : ℚ)) : ℚ) : E) • ((w : E) • x) := by
          rw [smul_smul, hwE]
          congr 1
          have : (y : E) ≠ 0 := by exact_mod_cast hy0
          push_cast
          field_simp
        rw [h2, psi_rat, algebraMap_smul]
        exact Submodule.smul_mem _ _ h1
    | zero =>
        intro c
        rw [smul_zero, map_zero]
        exact zero_mem _
    | add x y _ _ hx hy =>
        intro c
        rw [smul_add, map_add]
        exact add_mem (hx c) (hy c)
    | smul a x _ hx =>
        intro c
        rw [smul_smul]
        exact hx (c * a)
  have := key v (by rw [hL.span_eq_top]; exact Submodule.mem_top) 1
  rwa [one_smul] at this
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT
