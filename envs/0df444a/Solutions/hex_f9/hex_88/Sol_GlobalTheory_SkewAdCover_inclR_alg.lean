-- Prove2me | solution 1 for GlobalTheory.SkewAdCover.inclR_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T06:40:23.260338+00:00
-- url     : https://prove2.me/submissions/96341953-b3a0-47f1-86dc-7c4fde392046

import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_6d.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverSkewHermitianAdelicMatricesShrunkCompact
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine GlobalTheory.SphEis
open GlobalTheory.ResLine (IsHt SemiLat)
open GlobalTheory.Doubling (absE npow)
open Formalism.UG (cT bc)
noncomputable section
open GlobalTheory GlobalTheory.SkewAdCover
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.SkewAdCover
theorem _root_.solution (c : F) : inclR (F := F) (AF F) (algebraMap F E c) = algebraMap F (AF F ⊗[F] E) c :=
  (Algebra.TensorProduct.includeRight (R := F) (A := AF F) (B := E)).commutes c
end GlobalTheory.SkewAdCover
