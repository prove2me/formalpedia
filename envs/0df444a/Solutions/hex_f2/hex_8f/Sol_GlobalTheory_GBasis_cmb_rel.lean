-- Prove2me | solution 1 for GlobalTheory.GBasis.cmb_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:47:26.446874+00:00
-- url     : https://prove2.me/submissions/253a9096-722a-4b25-add7-4bbbc32eb92a

import Mathlib
import Definitions.hex_0e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFrameIff
import Definitions.hex_4d.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMinOn
import Definitions.hex_b9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsoSection
import Definitions.hex_6c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SectionPowerCalculusGeometricFibre
import Definitions.hex_07.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemMaximalIdeal
import Definitions.hex_cd.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormsOfAdapted
import Definitions.hex_09.hex_88.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpBijFAndExpandsFLin
import Definitions.hex_9a.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFramesOnUniformisedModelFibre
import Definitions.hex_96.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdaptedBasisAtTraitVsGenericBasis
import Theorems.hex_3c.hex_d5.Thm_GlobalTheory_GBasis_exists_cmb
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_e1.hex_6b.Thm_GlobalTheory_ZH_TorusVal_NormIs_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.LN GlobalTheory.Ex GlobalTheory.OneBasis
noncomputable section
open GlobalTheory GlobalTheory.GBasis
variable {R : Type} [CommRing R] [IsDomain R] {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {F : Type} [Field F] [Algebra (FractionRing R) F] {k : ℕ}
variable {M : Type} [AddCommGroup M] [Module F M] {E : SecA A F k → M → Prop}
namespace GlobalTheory.GBasis
theorem _root_.solution (hex : ∀ t, ∃ s, E t s)
    (hl : ∀ (t t' t'' : SecA A F k) (s s' : M) (c : F), E t s → E t' s' →
      (∀ j, t''.f j = liftFun A.A _ ((Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom c) * t.f j + t'.f j) →
      E t'' (c • s + s')) :
    ∀ {n : ℕ} (b : Fin n → SecA A F k) (s : Fin n → M) (a : Fin n → F) (t : SecA A F k), (∀ i, E (b i) (s i)) →
      Cmb b a t → E t (∑ i, a i • s i)
  | 0, _, _, _, t, _, h => by
    obtain ⟨s, hs⟩ := hex t
    have := hl t t t s s (-1) hs hs (fun j => by rw [h j, Fin.sum_univ_zero, mul_zero, add_zero])
    rw [neg_one_smul, neg_add_cancel] at this
    rwa [Fin.sum_univ_zero]
  | n + 1, b, s, a, t, hb, h => by
    obtain ⟨t', ht'⟩ := exists_cmb (fun i => b i.succ) (fun i => a i.succ)
    have ih := solution hex hl _ (fun i => s i.succ) _ t' (fun i => hb i.succ) ht'
    rw [Fin.sum_univ_succ]
    exact hl (b 0) t' t _ _ (a 0) (hb 0) ih fun j => by rw [h j, Fin.sum_univ_succ, ht' j]
end GlobalTheory.GBasis
