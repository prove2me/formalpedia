-- Prove2me | Theorems.hex_23.hex_2e.Thm_GlobalTheory_T_lattice_flag_rank_saturated
-- name    : GlobalTheory.T.lattice_flag_rank_saturated
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:23:02.659017+00:00
-- url     : https://prove2.me/theorems/232ee157-94c5-5622-a98a-63c41a9d7432
-- title:
--   T: lattice flag rank saturated
-- statement:
--   The T construction uses the lattice flag rank saturated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeFlagRankSaturatedStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeFlagRankSaturatedStatement.lean#L12-L13

import Mathlib
import Definitions.hex_6c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeFlagRankSaturated
import Definitions.hex_36.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LnStepFalse
import Definitions.hex_83.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeFlagRankSaturatedStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj
open GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.Toroidal GlobalTheory.LocM.Frm GlobalTheory.HeightParts
open GlobalTheory.GradedNorm GlobalTheory.LieHt
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.LieSmooth
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lattice_flag_rank_saturated : ∀ (K : Type) [Field K] [NumberField K] (V : Type) [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (h : HermFam K V) (E : Submodule (𝓞 K) V) (r : ℕ) (v : Fin r → V) (k : ℕ) (hk : k ≤ r), E.FG → LinearIndependent K v → Submodule.span K (Set.range v) ≤ Submodule.span K (E : Set V) → latRank K (E ⊓ (Submodule.span K (Set.range (v ∘ Fin.castLE hk))).restrictScalars (𝓞 K)) = k ∧ (E ⊓ (Submodule.span K (Set.range (v ∘ Fin.castLE hk))).restrictScalars (𝓞 K)).FG ∧ Submodule.span K ((E ⊓ (Submodule.span K (Set.range (v ∘ Fin.castLE hk))).restrictScalars (𝓞 K) : Submodule (𝓞 K) V) : Set V) = Submodule.span K (Set.range (v ∘ Fin.castLE hk)) ∧ ∀ i, lineHt h (E ⊓ (Submodule.span K (Set.range (v ∘ Fin.castLE hk))).restrictScalars (𝓞 K)) (v ∘ Fin.castLE hk) i = lineHt h E v (Fin.castLE hk i) := by sorry
