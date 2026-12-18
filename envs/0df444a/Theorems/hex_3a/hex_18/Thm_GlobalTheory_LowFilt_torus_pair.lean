-- Prove2me | Theorems.hex_3a.hex_18.Thm_GlobalTheory_LowFilt_torus_pair
-- name    : GlobalTheory.LowFilt.torus_pair
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T00:04:55.164845+00:00
-- url     : https://prove2.me/theorems/3a1820a0-2970-5a2f-acad-ebfe3f61bd57
-- title:
--   Low Filt: torus pair
-- statement:
--   The Low Filt construction uses the torus pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateIsoLatticePartSurjectiveCoisotropicKernel.lean#L63-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateIsoLatticePartSurjectiveCoisotropicKernel.lean#L63-L118

import Mathlib
import Definitions.hex_dd.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltGraded
import Definitions.hex_59.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmHostUnitAddConjEqOne
import Definitions.hex_35.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsToricRankOne
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LinearUniformisationTorsionIsomorphism
import Definitions.hex_8e.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIntegralDegenerationValues
import Definitions.hex_96.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusTorsionPointsCorrespondValues
import Definitions.hex_1d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FamiliesValuesCorrespond
import Definitions.hex_8c.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionPairingValuesOfFamiliesValues
import Definitions.hex_b0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationWeilPairingProperties
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_d9.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateIsoLatticePartSurjectiveCoisotropicKernel
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LowDat GlobalTheory.LowFilt
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LowFilt
open GlobalTheory.Ex
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.LowFilt.torus_pair (D : Datum H) {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
    (D₀ : DegPre R) [Module (𝓞 E) D₀.X] (oa : letI := H.starRing; D₀.OAct (𝓞 E)) (hev : D₀.PsiEven)
    (hB : D₀.TauBimult) (F : Type) [Field F] [IsAlgClosed F] [Algebra (FractionRing R) F] (I : TateIsoQ D D₀ oa F)
    (n : ℕ) (hn : 0 < n) (t t' : Multiplicative D₀.X →* Fˣ) (ht : t ^ n = 1) (ht' : t' ^ n = 1) :
    ∃ b b' : D.La, (∃ e, (I.ev n b).y = n • e) ∧
      (∀ a, I.ζ n ^ D.EF b a = t (Multiplicative.ofAdd (I.ev n a).y)) ∧
      (∀ a, I.ζ n ^ D.EF b' a = t' (Multiplicative.ofAdd (I.ev n a).y)) ∧ ((∃ e, b = b' + n • e) → t = t') := by sorry
