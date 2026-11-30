-- Prove2me | solution 1 for UpperTheory.G2.RowLab.Hyp.exists_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:45:35.225008+00:00
-- url     : https://prove2.me/submissions/072a75ee-2e54-47fe-b4fc-8c604ded8282

import Mathlib
import Definitions.hex_cb.hex_7d.Def_Formalism_LocalToGlobal_CharacterGerms_SelfConjugateRowData
import Definitions.hex_c4.hex_68.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieLab
import Definitions.hex_7e.hex_fb.Def_Formalism_LocalToGlobal_CharacterGerms_CartesianBoundOnCurves
import Definitions.hex_7a.hex_14.Def_Formalism_LocalToGlobal_CharacterGerms_RestNonneg
import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_4c.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsMulInvolutionAddOneMemPow
import Definitions.hex_cd.hex_d4.Def_Development_AutomorphicArithmetic_OrbitLabellings_RowLab
import Theorems.hex_42.hex_49.Thm_UpperTheory_G2_RowLab_Hyp_exists_pow_ge
import Theorems.hex_b1.hex_bd.Thm_UpperTheory_G2_RowLab_Hyp_depthIdeal_pow
import Theorems.hex_aa.hex_42.Thm_Formalism_BaseCaseIdentities_OrdGE_pow
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_a3.hex_ad.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul_int
import Theorems.hex_66.hex_df.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_pow
import Theorems.hex_e6.hex_f8.Thm_ReciprocityTheory_PGsh_Up_MulStable_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open UpperTheory UpperTheory.G2 UpperTheory.G2.RowLab UpperTheory.G2.RowLab.Hyp
variable {C : Type} [Field C] (V : VF C) {O : Type} [CommRing O] {A : Type}
namespace UpperTheory.G2.RowLab.Hyp
theorem _root_.solution [IsNoetherianRing O] [Finite A] (em : A → O →+* C) (hi : ∀ a x, V.Ge 0 (em a x)) (P : Ideal O)
    (hP : ∀ x ∈ P, ∀ a, V.MM (em a x)) : ∃ e : ℕ, ∀ n : ℕ, P ^ (e * n) ≤ depthIdeal V em hi n := by
  have h : P ≤ (depthIdeal V em hi 1).radical := by
    intro x hx
    choose m hm using fun a => exists_pow_ge (hP x hx a)
    obtain ⟨M, hM⟩ := (Set.finite_range m).bddAbove
    refine ⟨M, fun a => ?_⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (hM ⟨a, rfl⟩)
    rw [map_pow, hk, add_comm, pow_add]
    exact ((hi a x).pow k).mul_int (hm a)
  obtain ⟨e, he⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h (IsNoetherian.noetherian P)
  refine ⟨e, fun n => ?_⟩
  rw [pow_mul]
  exact le_trans (Ideal.pow_right_mono he n) (depthIdeal_pow V em hi n)
end UpperTheory.G2.RowLab.Hyp
