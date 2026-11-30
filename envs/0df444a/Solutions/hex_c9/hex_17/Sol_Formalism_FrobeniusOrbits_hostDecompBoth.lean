-- Prove2me | solution 1 for Formalism.FrobeniusOrbits.hostDecompBoth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:26:31.570991+00:00
-- url     : https://prove2.me/submissions/42ed9642-c154-4470-afb8-f247fbe3d7cf

import Mathlib
import Definitions.hex_7d.hex_df.Def_Formalism_FrobeniusOrbits_Statement
import Definitions.hex_59.hex_d6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Galois
import Definitions.hex_53.hex_a4.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_CoprimeTwoPow
import Definitions.hex_93.hex_66.Def_Formalism_TameInertiaTowers_TowerFieldFoundations
import Definitions.hex_4c.hex_bf.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Decomp
import Theorems.hex_ba.hex_84.Thm_Formalism_FrobeniusOrbits_hostDecomp
import Theorems.hex_ff.hex_7a.Thm_Formalism_FrobeniusOrbits_hostDecompConj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IntermediateField Ideal
open scoped Pointwise
noncomputable section
open Formalism Formalism.FrobeniusOrbits
open Formalism.TwoAdicCyclotomicDecomposition Formalism.FrobeniusOrbits.Galois
open Decomp
namespace Formalism.FrobeniusOrbits
theorem _root_.solution : HostDecomp ∧ HostDecompConj := ⟨hostDecomp, hostDecompConj⟩
end Formalism.FrobeniusOrbits
