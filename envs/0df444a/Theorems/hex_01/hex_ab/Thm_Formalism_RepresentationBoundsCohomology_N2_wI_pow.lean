-- Prove2me | Theorems.hex_01.hex_ab.Thm_Formalism_RepresentationBoundsCohomology_N2_wI_pow
-- name    : Formalism.RepresentationBoundsCohomology.N2.wI_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T19:39:40.367424+00:00
-- url     : https://prove2.me/theorems/01abe0c1-f68a-5571-b952-86507cc14390
-- title:
--   N2: w I pow
-- statement:
--   The N2 construction uses the w I pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/LagrangeExtensionCocycles/ExtensionCocycleProofs/ResidueSeriesExpansionHolds.lean#L30-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/LagrangeExtensionCocycles/ExtensionCocycleProofs/ResidueSeriesExpansionHolds.lean#L30-L36

import Definitions.hex_ab.hex_37.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_ResidueQuotientHolds
import Definitions.hex_0e.hex_9e.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_ResidueSeriesExpansionHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N2
variable {A : Type} [CommRing A]

theorem Formalism.RepresentationBoundsCohomology.N2.wI_pow (L Q : A) (W : ℕ) {e : ℕ} {z : A} (hz : z ∈ wI L Q W e) (n : ℕ) :
    z ^ n ∈ wI L Q W (n * e) := by sorry
