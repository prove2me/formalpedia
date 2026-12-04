-- Prove2me | solution 1 for GlobalTheory.LineDegMono.latRank_lineLat_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:21:07.229099+00:00
-- url     : https://prove2.me/submissions/9e482d14-e5d6-417a-ad7a-73e6a6bbd993

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_87.hex_08.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConjInvIff_a2aa89bece1d147f
import Definitions.hex_dc.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogHeightBoundFromInequalityStatement
import Definitions.hex_ff.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeBaseChangeStatement
import Definitions.hex_bb.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiFibrationLieLatticeFullStatement
import Definitions.hex_db.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetSlopeDegreeInequalityStatement
import Definitions.hex_60.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_PosSemidefOfForallCombination
import Definitions.hex_59.hex_09.Def_ReciprocityTheory_GeometryOfNumbers_MatrixArithmetic_WeakMatSt
import Definitions.hex_24.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsTerTer
import Definitions.hex_93.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDegreeLeUnderEmbedding

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LieHt
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.LineDegMono
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace GlobalTheory.LineDegMono
theorem _root_.solution (L : Submodule (𝓞 K) (Fin n → K)) {x : Fin n → K} (hx : x ≠ 0) :
    latRank K (lineLat L x) ≤ 1 := by
  unfold latRank
  have hle : Submodule.span K (lineLat L x : Set (Fin n → K)) ≤ Submodule.span K {x} := by
    rw [Submodule.span_le]
    intro y hy
    exact (Submodule.mem_inf.mp hy).2
  calc Module.finrank K (Submodule.span K (lineLat L x : Set (Fin n → K)))
      ≤ Module.finrank K (Submodule.span K {x}) := Submodule.finrank_mono hle
    _ = 1 := finrank_span_singleton hx
end GlobalTheory.LineDegMono
