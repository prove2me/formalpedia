-- Prove2me | Theorems.hex_02.hex_0d.Thm_GlobalTheory_LatChain_frame_of_content_gens
-- name    : GlobalTheory.LatChain.frame_of_content_gens
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:20:30.770998+00:00
-- url     : https://prove2.me/theorems/020d42e2-5bf8-57ea-80e7-41c703b174ee
-- title:
--   Lat Chain: frame of content gens
-- statement:
--   The Lat Chain construction uses the frame of content gens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TriangularFrameDiagonalRatios.lean#L38-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TriangularFrameDiagonalRatios.lean#L38-L194

import Definitions.hex_aa.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriModOfBlockTriangular
import Definitions.hex_d3.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriangularFrameDiagonalRatios
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx GlobalTheory.ConstLat GlobalTheory.LatChain Filter Topology
open scoped Classical
open GlobalTheory GlobalTheory.LatChain
variable {K : Type} [Field K] {N : ℕ}

theorem GlobalTheory.LatChain.frame_of_content_gens : ∀ (K : Type) [Field K] (N : ℕ) (R : Subring K) (M : Matrix (Fin N) (Fin N) K) (j : Fin N) (γ : K) (η : Fin (N + 1) → K), Fr R M → γ ∈ R → γ ≠ 0 → (∀ i, Gen R (gens γ (fun l => M⁻¹ l j) i) (η i)) → (∃ B : Matrix (Fin N) (Fin N) K, B.BlockTriangular id ∧ Fr R (dg j γ * M * B) ∧ ∀ i, B i i = η i.castSucc / η i.succ) ∧ (η 0)⁻¹ ∈ R ∧ η (Fin.last N) / γ ∈ R ∧ (∀ i, η i ∈ R ∧ γ / η i ∈ R) ∧ ∀ i : Fin N, η i.succ / η i.castSucc ∈ R ∧ ∃ α ∈ R, ∃ β ∈ R, η i.castSucc = α * M⁻¹ i j + β * η i.succ := by sorry
