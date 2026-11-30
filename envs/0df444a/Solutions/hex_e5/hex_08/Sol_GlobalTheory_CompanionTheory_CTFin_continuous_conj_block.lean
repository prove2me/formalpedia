-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CTFin.continuous_conj_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:39:35.862292+00:00
-- url     : https://prove2.me/submissions/2fcbc80e-7e59-43b0-8b9e-c1566ba7a2cb

import Mathlib
import Definitions.hex_30.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneMemGoodCT
import Definitions.hex_56.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspidalLieActionOfIsCuspForm
import Definitions.hex_b8.hex_d5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_NumFieldHosCountable
import Definitions.hex_e7.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermLeviParabolicFormula
import Theorems.hex_78.hex_9e.Thm_GlobalTheory_CompanionTheory_CTFin_continuous_nilM
import Theorems.hex_eb.hex_a9.Thm_GlobalTheory_CuspRep_JointCont_continuous_nilM


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTFin
variable {a r : ℕ} {R : Type} [CommRing R]
namespace GlobalTheory.CompanionTheory.CTFin
theorem _root_.solution {S : Type} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S]
    (B C : Matrix (Fin a) (Fin a) S) : Continuous (upperRightBlockConj B C : (BlockIx a r → S) → _) :=
  continuous_pi fun p =>
    ((continuous_const.matrix_mul continuous_nilM).matrix_mul continuous_const).matrix_elem _ _
end GlobalTheory.CompanionTheory.CTFin
