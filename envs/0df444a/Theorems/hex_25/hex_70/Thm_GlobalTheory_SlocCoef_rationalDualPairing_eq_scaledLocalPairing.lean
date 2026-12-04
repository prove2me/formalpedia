-- Prove2me | Theorems.hex_25.hex_70.Thm_GlobalTheory_SlocCoef_rationalDualPairing_eq_scaledLocalPairing
-- name    : GlobalTheory.SlocCoef.rationalDualPairing_eq_scaledLocalPairing
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:17:51.00208+00:00
-- url     : https://prove2.me/theorems/2570283b-d55b-5430-ba25-b4415b9d8b7d
-- title:
--   Sloc Coef: rational Dual Pairing eq scaled Local Pairing
-- statement:
--   The Sloc Coef construction uses the rational Dual Pairing eq scaled Local Pairing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SimpleRootCoefEqSuperdiagonalSumFrames.lean#L15-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SimpleRootCoefEqSuperdiagonalSumFrames.lean#L15-L51

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_54.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalExtend
import Definitions.hex_32.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsIntegralOfQuad
import Definitions.hex_85.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SimpleRootCoefEqSuperdiagonalSumFrames
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.HL GlobalTheory.LocOver
open scoped Pointwise ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SlocCoef

theorem GlobalTheory.SlocCoef.rationalDualPairing_eq_scaledLocalPairing {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {sig : E →ₐ[F] E} (A : Places F E sig) {r k : ℕ} (p : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (S : Frames (A.L p) r k) (Hm : Matrix (Fin (k + 2 * r + 1)) (Fin (k + 2 * r + 1)) E)
    (c : ((A.loc p).Fp)ˣ) (hHm : S.Hm = Hm.map (A.loc p).ιE)
    (fv : Fin (r + 1) → Fin (k + 2 * r + 1) → E) (ev : Fin r → Fin (k + 2 * r + 1) → E)
    (Sf : Fin (r + 1) → Fin (k + 2 * r + 1) → (A.loc p).Ep) (Se : Fin r → Fin (k + 2 * r + 1) → (A.loc p).Ep)
    (hfe : ∀ a : Fin (r + 1), algebraMap (A.loc p).Fp (A.loc p).Ep ((c : (A.loc p).Fp) ^ (r - (a : ℕ))) • Sf a = A.bc p (fv a))
    (hee : ∀ a : Fin r, Se a = algebraMap (A.loc p).Fp (A.loc p).Ep ((c : (A.loc p).Fp) ^ (r - (a : ℕ))) • A.bc p (ev a))
    (hd : ∀ a j, hf (A.L p) S.Hm (Sf a) (Se j) = if a = j.castSucc then 1 else 0)
    (b : Fin (r + 1)) (a : Fin r) :
    ∑ i, ∑ j, fv b i * Hm i j * sig (ev a j) = if b = a.castSucc then 1 else 0 := by sorry
