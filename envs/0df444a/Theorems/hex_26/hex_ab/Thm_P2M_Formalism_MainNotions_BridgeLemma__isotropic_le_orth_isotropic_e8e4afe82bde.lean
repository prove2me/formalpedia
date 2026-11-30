-- Prove2me | Theorems.hex_26.hex_ab.Thm_P2M_Formalism_MainNotions_BridgeLemma__isotropic_le_orth_isotropic_e8e4afe82bde
-- name    : P2M_Formalism_MainNotions_BridgeLemma__isotropic_le_orth_isotropic_e8e4afe82bde
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:00:01.298059+00:00
-- url     : https://prove2.me/theorems/26abd391-4fa2-5265-91ac-523d1a6f139b
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  isotropic le orth isotropic e8e4afe82bde: P2 M Formalism Main Notions Bridge Lemma  isotropic le orth isotropic e8e4afe82bde
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  isotropic le orth isotropic e8e4afe82bde construction uses the P2 M Formalism Main Notions Bridge Lemma  isotropic le orth isotropic e8e4afe82bde property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/LiftsConjugateUnderStabilizer.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/LiftsConjugateUnderStabilizer.lean#L29-L34

import Definitions.hex_0d.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GluingMassOfIsoAutCountGenus
import Definitions.hex_8d.hex_26.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_LiftsConjugateUnderStabilizer
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticesTheory Formalism.ThetaLiftIndependence.LatticeLiftIndependence
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem P2M_Formalism_MainNotions_BridgeLemma__isotropic_le_orth_isotropic_e8e4afe82bde {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) : F0.X ≤ orth (hS D) F0.X := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«isotropic_le_orth_isotropic» := P2M_Formalism_MainNotions_BridgeLemma__isotropic_le_orth_isotropic_e8e4afe82bde
