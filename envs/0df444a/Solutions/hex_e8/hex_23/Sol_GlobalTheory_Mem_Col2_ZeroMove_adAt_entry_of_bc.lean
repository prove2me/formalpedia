-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.ZeroMove.adAt_entry_of_bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:06:06.918726+00:00
-- url     : https://prove2.me/submissions/cdd13890-d9db-4b6b-b28f-407c38409f07

import Mathlib
import Definitions.hex_0f.hex_40.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ReadsMove
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Definitions.hex_32.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroClassesBijectiveSameDeco
import Definitions.hex_db.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdelicPointDecoratedLatticeAllTwists
import Definitions.hex_82.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemberLevelPrimeNotMemUnderLevelPrimes
import Definitions.hex_2e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevOkTwists
import Definitions.hex_9c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalGroupElementEqLevelComponentBadPrime
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_29.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalMoveClassRepIffLocalConditions
import Definitions.hex_63.hex_0a.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitC
import Definitions.hex_c1.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyEquivClassSet
import Definitions.hex_e1.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemberRepresentativeMovedAtTwistEqTupleFrames
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_91.hex_11.Thm_GlobalTheory_Mem_Col2_AdT_LocSplice_adAt_eq_of_prV
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix GlobalTheory.TwU GlobalTheory.TwU.AtTrue
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.ZeroMove
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.Mem.Col2.ZeroMove
theorem _root_.solution {n : ℕ} (P : HeightOneSpectrum (𝓞 E)) {η η' : GL (Fin n) (AfE F E)}
    (h : bc (prV (E := E) (P.under (𝓞 F))) η = bc (prV (E := E) (P.under (𝓞 F))) η') (i j : Fin n) :
    adAt F P (η.1 i j) = adAt F P (η'.1 i j) := by
  have e := congrArg (fun z : GL (Fin n) (E ⊗[F] (P.under (𝓞 F)).adicCompletion F) => z.1 i j) h
  exact AdT.LocSplice.adAt_eq_of_prV P e
end GlobalTheory.Mem.Col2.ZeroMove
