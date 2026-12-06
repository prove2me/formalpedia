-- Prove2me | solution 2 for GlobalTheory.ThetaConst.IsLevWith.unique_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:20:15.728624+00:00
-- url     : https://prove2.me/submissions/e8b517b2-9fcc-4bba-8d58-fa93cf52e86a

import Mathlib
import Definitions.hex_08.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FullLinearLevelCoverBaseChangeTorsor
import Definitions.hex_61.hex_44.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalWeilPairingPullbackExistsUnique
import Definitions.hex_5e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ConnectionLinearInSection
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_5c.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLevWithGeometric
import Theorems.hex_a9.hex_bc.Thm_GlobalTheory_ThetaConst_exists_sep
import Theorems.hex_93.hex_32.Thm_GlobalTheory_ThetaConst_modN_of_forall_dvd
import Theorems.hex_6f.hex_63.Thm_GlobalTheory_ThetaConst_weilIs_unique
import Theorems.hex_ab.hex_8c.Thm_GlobalTheory_CommutatorPairing_weilIs_unique
import Theorems.hex_70.hex_76.Thm_GlobalTheory_FullLevel_injective_of_local
import Theorems.hex_67.hex_b9.Thm_GlobalTheory_FullLevel_mk_eq_iff
import Theorems.hex_55.hex_2a.Thm_GlobalTheory_FullLevel_onto_of_local
import Theorems.hex_a0.hex_43.Thm_GlobalTheory_FullLevel_pow_eq_one
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_3c.hex_88.Thm_GlobalTheory_PairingLocus_pow_eq_one
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaConst
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.EtaForm
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)
variable {Xo}
namespace GlobalTheory.ThetaConst
namespace IsLevWith
theorem _root_.solution {k : ℕ} (hk : k ∣ l.M) {K : Type} [Field K] {x0 : Sp K ⟶ Xo.X} {ζ : Kˣ}
    (hζ : IsPrimitiveRoot ζ k) {ev ev' : LatMod Dw k → (ptO Xo x0 ⟶ Xo.univ.t.G)} (h : IsLevWith Xo k ζ x0 ev)
    (h' : IsLevWith Xo k ζ x0 ev') : ev = ev' := by
  have hk0 : 0 < k := Nat.pos_of_dvd_of_pos hk (by have := l.three_le; omega)
  obtain ⟨e, he, -, -, hf⟩ := exists_sep l
  funext q
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨q', hq'⟩ := FullLevel.onto_of_local Xo GlobalTheory.firstFiveLaws.1 hk0 h.1 (ev' (Submodule.Quotient.mk a))
    (FullLevel.pow_eq_one Xo h'.1 _)
  obtain ⟨a', rfl⟩ := Submodule.Quotient.mk_surjective _ q'
  have hh : ∀ b ∈ (Mfr l • ⊤ : Submodule (𝓞 E) Dw.La), ev (Submodule.Quotient.mk b) = ev' (Submodule.Quotient.mk b) :=
    fun b hb => (h.2.1 b hb).trans (h'.2.1 b hb).symm
  have h1 : Dw.ModN k (e • a - e • a') := by
    rw [← FullLevel.mk_eq_iff]
    apply FullLevel.injective_of_local Xo h.1
    rw [hh _ (Submodule.smul_mem_smul he trivial), Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul, h.1.2.1,
      h'.1.2.1, hq']
  have h2 : Dw.ModN k ((1 - e) • (a - a')) := modN_of_forall_dvd hk0 fun y => by
    have hy := Submodule.smul_mem_smul hf (Submodule.mem_top (x := y))
    have w1 := h.2.2 a' (H.bar (1 - e) • y)
    rw [hq', hh _ hy] at w1
    have w2 := weilIs_unique Xo (h'.2.2 a (H.bar (1 - e) • y)) w1
    rw [Dw.adj, map_sub, LinearMap.sub_apply, ← hζ.zpow_eq_one_iff_dvd, zpow_sub, w2, mul_inv_cancel]
  rw [← hq']
  congr 1
  rw [FullLevel.mk_eq_iff]
  obtain ⟨x, hx⟩ := h1
  obtain ⟨y, hy⟩ := h2
  exact ⟨x + y, by rw [smul_add, ← hx, ← hy, sub_smul, one_smul, smul_sub]; abel⟩
end IsLevWith
end GlobalTheory.ThetaConst
