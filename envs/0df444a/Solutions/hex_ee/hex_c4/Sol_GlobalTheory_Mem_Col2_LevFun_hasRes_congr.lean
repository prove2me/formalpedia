-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.LevFun.hasRes_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:22:02.624585+00:00
-- url     : https://prove2.me/submissions/5e2cb674-59e8-4843-966b-65952d9d4b2e

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_58.hex_a8.Def_Formalism_LocalToGlobal_Columns_RecLevelLocF
import Definitions.hex_eb.hex_f0.Def_Formalism_LocalToGlobal_Columns_RecLevelLocP
import Definitions.hex_28.hex_ac.Def_Formalism_LocalToGlobal_Columns_BtExistsSmulLeOfFg
import Definitions.hex_82.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelFunctionalLevelVectorLaws
import Definitions.hex_3d.hex_0d.Def_Formalism_LocalToGlobal_Columns_AdelicLemmas
import Definitions.hex_32.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartTiedLevelChain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.LevFun
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)}
namespace GlobalTheory.Mem.Col2.LevFun
theorem _root_.solution {z z' : P.adicCompletion E} {c : 𝓞 E ⧸ P.asIdeal} (h : HasRes P z c) (h' : Valued.v (z' - z) < 1) :
    HasRes P z' c := by
  obtain ⟨r, e, hr⟩ := h
  refine ⟨r, e, ?_⟩
  have := Valuation.map_add_lt _ h' hr
  rwa [sub_add_sub_cancel] at this
end GlobalTheory.Mem.Col2.LevFun
