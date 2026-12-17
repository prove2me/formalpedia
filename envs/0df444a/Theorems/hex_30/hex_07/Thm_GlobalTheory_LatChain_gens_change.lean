-- Prove2me | Theorems.hex_30.hex_07.Thm_GlobalTheory_LatChain_gens_change
-- name    : GlobalTheory.LatChain.gens_change
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:49:39.108331+00:00
-- url     : https://prove2.me/theorems/3007580c-2e44-52c6-9fbc-846d5e2f5e4b
-- title:
--   Lat Chain: gens change
-- statement:
--   The Lat Chain construction uses the gens change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalGeneratorsCohereNearPoint.lean#L11-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalGeneratorsCohereNearPoint.lean#L11-L32

import Mathlib
import Definitions.hex_aa.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriModOfBlockTriangular
import Definitions.hex_b0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriangularModulusInverseStatement
import Definitions.hex_c7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TridiagonalModuleLocalGeneratorsStatement
import Definitions.hex_eb.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalGeneratorsCohereNearPoint
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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

theorem GlobalTheory.LatChain.gens_change {K : Type} [Field K] {N : ℕ} {R : Subring K} {γ b : K} {A B : Matrix (Fin N) (Fin N) K} {d : Fin N → K}
    (j : Fin N) (hγ : γ ∈ R) (hb : b ∈ R) (hs : Small R (γ * b)) (hA : Fr R A) (hB : Fr R B)
    (H : TriMod R (γ * b) (A⁻¹ * B) d) :
    (∀ i s, Lc R (gens γ (fun l => A⁻¹ l j) i) (gens γ (fun l => B⁻¹ l j) i s) ∧
      Lc R (gens γ (fun l => B⁻¹ l j) i) (gens γ (fun l => A⁻¹ l j) i s)) ∧
    ∀ i : Fin N, (d i ≠ 0 ∧ d i ∈ R ∧ (d i)⁻¹ ∈ R) ∧
      Lc R (gens γ (fun l => B⁻¹ l j) i.succ) (A⁻¹ i j - d i * B⁻¹ i j) := by sorry
