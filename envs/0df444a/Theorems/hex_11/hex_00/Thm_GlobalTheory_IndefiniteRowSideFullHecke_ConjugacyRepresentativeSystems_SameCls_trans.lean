-- Prove2me | Theorems.hex_11.hex_00.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ConjugacyRepresentativeSystems_SameCls_trans
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.ConjugacyRepresentativeSystems.SameCls.trans
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T18:51:59.318193+00:00
-- url     : https://prove2.me/theorems/110010a3-c8bf-5b1c-af09-c5475007e8b5
-- title:
--   Same Cls: trans
-- statement:
--   The Same Cls construction uses the trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/ConjugacyRepresentativeSystems.lean#L35-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/ConjugacyRepresentativeSystems.lean#L35-L40

import Mathlib
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_99.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ConjugacyRepresentativeSystems
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ConjugacyRepresentativeSystems
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}

theorem GlobalTheory.IndefiniteRowSideFullHecke.ConjugacyRepresentativeSystems.SameCls.trans {d d' d'' : DecoSet E n ST SG} (h : SameCls d d') (h' : SameCls d' d'') :
    SameCls d d'' := by sorry
