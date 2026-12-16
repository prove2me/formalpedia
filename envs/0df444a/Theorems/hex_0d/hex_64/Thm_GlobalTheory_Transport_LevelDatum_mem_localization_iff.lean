-- Prove2me | Theorems.hex_0d.hex_64.Thm_GlobalTheory_Transport_LevelDatum_mem_localization_iff
-- name    : GlobalTheory.Transport.LevelDatum.mem_localization_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:01:07.900307+00:00
-- url     : https://prove2.me/theorems/0d645373-006f-55c6-996a-59e28987b195
-- title:
--   Level Datum: mem localization iff
-- statement:
--   The Level Datum construction uses the mem localization iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PhiTTransport.lean#L18-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PhiTTransport.lean#L18-L47

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_6a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CongAt
import Definitions.hex_b4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedInvMulLe
import Definitions.hex_c1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValSubLtOfHasRes
import Definitions.hex_39.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicMatrixCongruenceBadPrimeIffCompletion
import Definitions.hex_38.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PhiTTransport
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_8d.hex_66.Thm_GlobalTheory_LatBasisAt_mem_localization_iff
import Theorems.hex_e6.hex_56.Thm_PI_LocGlobInclWork_mem_localization_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Transport GlobalTheory.Transport.LevelDatum
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]

theorem GlobalTheory.Transport.LevelDatum.mem_localization_iff {n : ℕ} {g : GL (Fin n) (AfE F E)} {N : Submodule (𝓞 E) (Sp E n)} (hN : Submodule.IsLattice E N)
    (hg : Formalism.L2.Herm.Carries g (stdLat E n) N) (P : HeightOneSpectrum (𝓞 E)) (z : Sp E n) :
    z ∈ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal N ↔ ∀ i, Valued.v (adAt F P (Col2.pullV g z i)) ≤ 1 := by sorry
