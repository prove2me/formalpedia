-- Prove2me | solution 2 for GlobalTheory.Mem.Col2.PerLaw.stX_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T22:22:07.371297+00:00
-- url     : https://prove2.me/submissions/0d8eeae8-a9ef-4df7-adc0-532ef62daeb4

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_ae.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrimeNotMemOfMemQE
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_45.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnsPeriodMapDatumOkAndOverLevelPrime
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_37.hex_eb.Thm_GlobalTheory_Mem_Col2_levQX_finiteIndex
import Theorems.hex_c4.hex_ad.Thm_GlobalTheory_Mem_Col2_levQX_root
import Theorems.hex_7c.hex_bc.Thm_GlobalTheory_Mem_Col2_stepY_ok


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.PerLaw
variable {B : Base} {X : PreX B.toPre} {I : TC B X}
namespace GlobalTheory.Mem.Col2.PerLaw
theorem _root_.solution (a : I.ι) : (I.stX a).Ok :=
  stepY_ok (Ys.triv B.fields _) Unit (fun _ => rowTyG I.Ch I.Ps) (fun _ => levQX B.R I.sel (I.tup a)) (fun _ => True)
    (base_fields_primes_ok B X).1 (fun _ => levQX_finiteIndex I.sel (I.tup a))
    (fun _ P g => (levQX_root (R := B.R) I.sel (I.tup a) P).imp fun _ hm => ⟨hm.1, hm.2 g⟩) fun _ _ => Set.finite_singleton _
end GlobalTheory.Mem.Col2.PerLaw
