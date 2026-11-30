-- Prove2me | Theorems.hex_05.hex_c4.Thm_MassDataMassesW_KCptW_loc_of_matStab
-- name    : MassDataMassesW.KCptW.loc_of_matStab
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:54:01.396712+00:00
-- url     : https://prove2.me/theorems/05c4f8f4-f468-5877-a9d6-02e50bf55417
-- title:
--   KCpt W: loc of mat Stab
-- statement:
--   The KCpt W construction uses the loc of mat Stab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/TensLiftSelf.lean#L91-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/TensLiftSelf.lean#L91-L95

import Definitions.hex_8b.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_StrongApproxN
import Definitions.hex_66.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LatStab
import Definitions.hex_46.hex_92.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensVolS
import Definitions.hex_63.hex_6b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_TensLiftSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataMassesW MassDataMassesW.KCptW
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures MeasureTheory NumberField IsDedekindDomain
  Topology PI.AdicCompletionValuation MassDataLevelSSteps.LatTop MassDataLevelSSteps Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n : ℕ}

theorem MassDataMassesW.KCptW.loc_of_matStab (Λ : Set (Fin n → E)) {m : Matrix (Fin n) (Fin n) (Af F ⊗[F] E)}
    (hm : m ∈ matStab (latHat (F := F) Λ)) (v : HeightOneSpectrum (𝓞 F)) {y : Fin n → Fv F v ⊗[F] E}
    (hy : y ∈ latLoc (E := E) v Λ) : (m.map (tensMap (E := E) (evalV F v))) *ᵥ y ∈ latLoc (E := E) v Λ := by sorry
