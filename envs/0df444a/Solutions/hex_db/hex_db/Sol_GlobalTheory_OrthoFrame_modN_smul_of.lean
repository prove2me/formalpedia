-- Prove2me | solution 1 for GlobalTheory.OrthoFrame.modN_smul_of
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T02:47:47.462508+00:00
-- url     : https://prove2.me/submissions/c59cd70b-8b10-4791-98fd-9ce41c9168c8

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_41.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormEquationModN
import Definitions.hex_bd.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRepresentModRingOfIntegers
import Definitions.hex_7c.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftBasisModN
import Definitions.hex_c8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrthonormalOfFinite
import Definitions.hex_47.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeBasisModN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.OrthoFrame
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {H : Host E} {D : Datum H} {N : ℕ}
theorem solution (c : 𝓞 E) (x : D.La) (hc : ∃ b : 𝓞 E, c = N • b) : D.ModN N (c • x) := by
  rcases hc with ⟨b, rfl⟩
  exact ⟨b • x, by rw [smul_assoc]⟩
