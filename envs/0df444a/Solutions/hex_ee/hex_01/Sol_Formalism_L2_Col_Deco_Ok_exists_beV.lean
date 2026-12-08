-- Prove2me | solution 1 for Formalism.L2.Col.Deco.Ok.exists_beV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T01:30:30.856752+00:00
-- url     : https://prove2.me/submissions/c5ef50e8-2d59-4bf0-9e18-d7acc71347ef

import Definitions.hex_6c.hex_81.Def_Formalism_LocalToGlobal_Columns_RefXi1Above
import Definitions.hex_56.hex_43.Def_Formalism_LocalToGlobal_Columns_ExistsYOfOfMemYbSet
import Theorems.hex_8e.hex_e7.Thm_Formalism_L2_Col_Deco_Ok_be_sum
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
namespace Deco.Ok
theorem _root_.solution {d : Deco E n ST SG} (hd : d.Ok) (c : ∀ w : SG, Fin n → 𝓞 E ⧸ w.1.asIdeal) :
    ∃ x ∈ d.N, ∀ w, d.be w x = c w := by
  classical
  choose x hx hxc using fun w : SG => hd.be_surj w (c w)
  have hcop : Pairwise fun w w' : SG => IsCoprime w.1.asIdeal w'.1.asIdeal := fun w w' hne => by
    show IsCoprime w.1.asIdeal w'.1.asIdeal
    rw [Ideal.isCoprime_iff_sup_eq]
    exact Ideal.IsMaximal.coprime_of_ne w.1.isMaximal w'.1.isMaximal fun h => hne (Subtype.ext (HeightOneSpectrum.ext h))
  choose a ha using fun w₀ : SG => Ideal.exists_forall_sub_mem_ideal hcop fun w : SG => if w = w₀ then (1 : 𝓞 E) else 0
  refine ⟨∑ w₀ : SG, a w₀ • x w₀, Submodule.sum_mem _ fun w₀ _ => Submodule.smul_mem _ _ (hx w₀), fun w => ?_⟩
  rw [hd.be_sum w _ _ fun w₀ _ => le_locP w.1 d.N (Submodule.smul_mem _ _ (hx w₀)), Finset.sum_eq_single w]
  · rw [hd.be_smul w _ _ (le_locP w.1 d.N (hx w)), hxc]
    have h1 := ha w w
    rw [if_pos rfl] at h1
    rw [(Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 h1, map_one, one_smul]
  · intro w₀ _ hne
    rw [hd.be_smul w _ _ (le_locP w.1 d.N (hx w₀))]
    have h1 := ha w₀ w
    rw [if_neg (Ne.symm hne), sub_zero] at h1
    rw [Ideal.Quotient.eq_zero_iff_mem.2 h1, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ w) h
end Deco.Ok
end Formalism.L2.Col
