-- Prove2me | solution 1 for GlobalTheory.T.lie_lattice_read_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T07:06:04.097111+00:00
-- url     : https://prove2.me/submissions/57df40a2-4333-4b99-90dc-cbeb00484fab

import Mathlib
import Definitions.hex_33.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieLatticeReadBound
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_6a.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieCoordLat
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_99.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieLatticeReadBoundStatement
import Theorems.hex_a8.hex_9a.Thm_GlobalTheory_LieSmooth_readsAt_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.TrueGeo GlobalTheory.ShFam.Pad GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.HeightParts
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Hypotheses2 → HypothesesH → OnObj fun D O _ _ _ _ => ∃ C : ℝ, ∀ (y : Pt O.s) (K : Type) [Field K] [NumberField K]
  (L : Submodule (𝓞 K) (Fin (D.R.f * O.N) → K)) (h : HermFam K (Fin (D.R.f * O.N) → K)),
    IsLieAt O y K L h → ReadsAt O (ref0 O) y h L C := by
  first | exact @GlobalTheory.LieSmooth.readsAt_smooth | exact GlobalTheory.LieSmooth.readsAt_smooth | (intros; apply GlobalTheory.LieSmooth.readsAt_smooth <;> assumption)
end _root_.GlobalTheory.T
