-- Prove2me | Theorems.hex_31.hex_5b.Thm_GlobalTheory_Mem_ChiDet_ordSub_detSub_stdL
-- name    : GlobalTheory.Mem.ChiDet.ordSub_detSub_stdL
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:48:27.322927+00:00
-- url     : https://prove2.me/theorems/315b81cb-5e0f-5e64-8189-67252aeb12a0
-- title:
--   Chi Det: ord Sub det Sub std L
-- statement:
--   The Chi Det construction uses the ord Sub det Sub std L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OrdSubDetSubStdL.lean#L43-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OrdSubDetSubStdL.lean#L43-L48

import Mathlib
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_15.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdFNonnegOfIsInteger
import Definitions.hex_de.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryDeterminantKernelOpenAndFactor
import Definitions.hex_27.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TildeCharacterOnUnitary
import Definitions.hex_c8.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdSubDetSubStdL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.ChiDet
variable {R : Ranks} (H : Formalism.BasicNotions.Host R)

theorem GlobalTheory.Mem.ChiDet.ordSub_detSub_stdL (N : ℕ) (w : HeightOneSpectrum (𝓞 H.E)) : ordSub w (detSub (Th.stdL H N)) = 0 := by sorry
