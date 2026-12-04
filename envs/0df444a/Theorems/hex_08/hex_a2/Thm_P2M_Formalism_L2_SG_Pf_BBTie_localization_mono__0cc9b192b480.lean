-- Prove2me | Theorems.hex_08.hex_a2.Thm_P2M_Formalism_L2_SG_Pf_BBTie_localization_mono__0cc9b192b480
-- name    : P2M_Formalism_L2_SG_Pf_BBTie_localization_mono__0cc9b192b480
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:05:11.709563+00:00
-- url     : https://prove2.me/theorems/08a2b3e3-587b-5004-977d-2307e37ba61a
-- title:
--   P2 M Formalism L2 SG Pf BBTie localization mono  0cc9b192b480: P2 M Formalism L2 SG Pf BBTie localization mono  0cc9b192b480
-- statement:
--   The P2 M Formalism L2 SG Pf BBTie localization mono  0cc9b192b480 construction uses the P2 M Formalism L2 SG Pf BBTie localization mono  0cc9b192b480 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalDiscriminantIsUnit.lean#L615-L619
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalDiscriminantIsUnit.lean#L615-L619

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_74.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_GramJoint
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_81.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_EFSymmCont
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef
  Formalism.L2.SG.Saturated Formalism.L2.SG.TermLoc ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}
open Formalism.L2.SG.Pf.BBTie
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}

theorem P2M_Formalism_L2_SG_Pf_BBTie_localization_mono__0cc9b192b480 (P : Ideal (𝓞 E)) [P.IsPrime] {A B : Submodule (𝓞 E) S.V} (h : A ≤ B) :
    Formalism.HermitianLatticesTheory.localization₂ P A ≤ Formalism.HermitianLatticesTheory.localization₂ P B := by sorry

alias «Formalism».«L2».«SG».«Pf».«BBTie».«localization_mono₄» := P2M_Formalism_L2_SG_Pf_BBTie_localization_mono__0cc9b192b480
