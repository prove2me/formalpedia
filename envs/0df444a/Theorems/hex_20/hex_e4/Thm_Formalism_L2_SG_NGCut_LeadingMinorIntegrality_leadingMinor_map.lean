-- Prove2me | Theorems.hex_20.hex_e4.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_leadingMinor_map
-- name    : Formalism.L2.SG.NGCut.LeadingMinorIntegrality.leadingMinor_map
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T15:47:46.391894+00:00
-- url     : https://prove2.me/theorems/20e47d57-55bc-5804-9abf-6790697f5c25
-- title:
--   Leading Minor Integrality: leading Minor map
-- statement:
--   The Leading Minor Integrality construction uses the leading Minor map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/StepNormOneOfLeaves.lean#L106-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/StepNormOneOfLeaves.lean#L106-L110

import Mathlib
import Definitions.hex_b3.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadingMinorIntegrality
import Definitions.hex_32.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepNormOneOfLeaves
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.BesselShellMomentBounds Formalism.HermitianLatticeCounting.ExpansionTerms Formalism.L2.SG.RowsConc
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.LeadingMinorIntegrality
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E

theorem Formalism.L2.SG.NGCut.LeadingMinorIntegrality.leadingMinor_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {d : ℕ} (M : Matrix (Fin d) (Fin d) R)
    (q : ℕ) : leadingPrincipalMinor (M.map f) q = f (leadingPrincipalMinor M q) := by sorry
