-- Prove2me | Theorems.hex_29.hex_38.Thm_P2M_PositivityTheory_SiegelWeilFormula_Avac_q_conj__07b15efe0fc4
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Avac_q_conj__07b15efe0fc4
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:32:42.733935+00:00
-- url     : https://prove2.me/theorems/2938ff6e-0bf7-5ec8-abdb-47aea3cc91e2
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Avac q conj  07b15efe0fc4: P2 M Positivity Theory Siegel Weil Formula Avac q conj  07b15efe0fc4
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Avac q conj  07b15efe0fc4 construction uses the P2 M Positivity Theory Siegel Weil Formula Avac q conj  07b15efe0fc4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/VacuumIwasawa/IdentityOnLastEmbedding.lean#L102-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/VacuumIwasawa/IdentityOnLastEmbedding.lean#L102-L109

import Definitions.hex_e6.hex_0b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_VacuumIwasawa_IwaCut
import Definitions.hex_71.hex_83.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_VacuumIwasawa_IdentityOnLastEmbedding
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Avac
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
local notation:70 X:70 " ⬝ " Y:71 => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid X Y

theorem P2M_PositivityTheory_SiegelWeilFormula_Avac_q_conj__07b15efe0fc4 {d : SD σ} (L : LD d) {q : d.G} {lam : (AE F E)ˣ} (hq : IsQ F E L.i₀ (inFrame d.b q) lam) (g : L.sd.G) :
    IsQ F E L.i₀ (inFrame d.b (L.j g * q * (L.j g)⁻¹)) lam := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Avac».«q_conj'» := P2M_PositivityTheory_SiegelWeilFormula_Avac_q_conj__07b15efe0fc4
