-- Prove2me | Theorems.hex_48.hex_ba.Thm_Formalism_L2_SG_Pf_LocTr_val_alg
-- name    : Formalism.L2.SG.Pf.LocTr.val_alg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:56:19.231359+00:00
-- url     : https://prove2.me/theorems/48bae890-bbba-54f6-b3e4-e95e64040ab8
-- title:
--   Loc Tr: val alg
-- statement:
--   The Loc Tr construction uses the val alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocTrDual.lean#L156-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocTrDual.lean#L156-L160

import Mathlib
import Definitions.hex_2b.hex_9d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_CondStd
import Definitions.hex_6d.hex_c9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DiffGenLoc
import Definitions.hex_bb.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocTrDual
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_55.hex_8d.Thm_PIW_AdelClassFin_DictRing_val_alg
import Theorems.hex_74.hex_35.Thm_PI_DiffGenLoc_UnitaryGroupMassFormula_val_alg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors WithZero
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocTr
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

theorem Formalism.L2.SG.Pf.LocTr.val_alg (w : HeightOneSpectrum (𝓞 F)) (q : F) :
    Valued.v (algebraMap F (w.adicCompletion F) q) = w.valuation F q := by sorry
