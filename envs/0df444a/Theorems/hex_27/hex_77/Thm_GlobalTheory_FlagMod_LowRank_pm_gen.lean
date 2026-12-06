-- Prove2me | Theorems.hex_27.hex_77.Thm_GlobalTheory_FlagMod_LowRank_pm_gen
-- name    : GlobalTheory.FlagMod.LowRank.pm_gen
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:09:32.457659+00:00
-- url     : https://prove2.me/theorems/2777c63e-d793-5ba6-9613-3be7d520282a
-- title:
--   Low Rank: pm gen
-- statement:
--   The Low Rank construction uses the pm gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsFlagModelField.lean#L187-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsFlagModelField.lean#L187-L201

import Mathlib
import Definitions.hex_d7.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnitaryWeightExponentVectorSignatureWeightMuZero
import Definitions.hex_36.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsRingHomOfIsLieComb
import Definitions.hex_a8.hex_db.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FinrankEqOfExistsUniqueComb
import Definitions.hex_39.hex_83.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsEigenProjectorRingOfIntegers
import Definitions.hex_3b.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsOpenImmersionOfSurj
import Definitions.hex_6b.hex_47.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelField
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagMod GlobalTheory.FlagMod.LowRank
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable {O : Type} [CommRing O] {β : O →+* c.F}
variable {Y : Model Xo c β} {S : Type} [CommRing S]
variable (p : Proj β)

theorem GlobalTheory.FlagMod.LowRank.pm_gen [Algebra c.F S] (M : MChart Y) (σ : E →+* ℂ) {y : Sp S ⟶ Xo.XF c}
    (hy : y ≫ pullback.snd _ _ = spMap (algebraMap c.F S)) (h : ⊤ ≤ (y ≫ Y.j) ⁻¹ᵁ M.U) :
    (∀ cv, M.Eig (ev _ M.U h) σ cv ↔ ((pm p M σ).map (ev _ M.U h)).mulVec cv = cv) ∧
      (pm p M σ).map (ev _ M.U h) * (pm p M σ).map (ev _ M.U h) = (pm p M σ).map (ev _ M.U h) := by sorry
