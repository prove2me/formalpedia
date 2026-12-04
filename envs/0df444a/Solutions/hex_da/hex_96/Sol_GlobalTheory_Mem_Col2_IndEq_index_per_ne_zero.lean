-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.IndEq.index_per_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:22:08.149367+00:00
-- url     : https://prove2.me/submissions/fe85da1a-ed6a-4b9b-bae9-9dc5f528062c

import Mathlib
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_a4.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAlgOfFinite
import Definitions.hex_75.hex_38.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaMovedCosetIndicatorVacuumShape
import Definitions.hex_a1.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLiftHalfLatticeRational
import Definitions.hex_d7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GmapToAddSubgroup
import Theorems.hex_a1.hex_32.Thm_Formalism_L2_Ker_heisHyp_of
import Theorems.hex_6b.hex_e1.Thm_GlobalTheory_MomT_ThShape_embH_injective
import Theorems.hex_7e.hex_fe.Thm_GlobalTheory_ThetaMove_embH_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT GlobalTheory.Mem.Col2.JetEx GlobalTheory.MomT.ThShape
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.IndEq
namespace GlobalTheory.Mem.Col2.IndEq
theorem _root_.solution {X : Fields} (A : Amb X) {a b : ℕ} {S : Finset (HeightOneSpectrum (𝓞 X.E))}
    {N : Submodule (𝓞 X.E) (Sp X.E a)} {N' : Submodule (𝓞 X.E) (Sp X.E b)} {c : ℕ} (hL : A.LaHyp a b S)
    (hN : IsSdLat N) (hN' : IsSdLat N') (hc : 0 < c) :
    (per A N N').toAddSubgroup.relIndex (halfBO S (per A N N') c).toAddSubgroup ≠ 0 := by
  have h := (((heisHyp_of A a b S hL).2.2.2.2 N N' hN hN').2 c hc).2.2.1
  rwa [← AddSubgroup.relIndex_map_map_of_injective _ _ (embH_injective A hL.1 hL.2.1)]
end GlobalTheory.Mem.Col2.IndEq
