-- Prove2me | solution 1 for Formalism.MainNotions.BlochKatoDuality.Br.isDualLat1_flip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:02:08.002505+00:00
-- url     : https://prove2.me/submissions/b425a9c2-5d93-4864-89c4-d70faad27e07

import Definitions.hex_eb.hex_bc.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoDuality
import Definitions.hex_3d.hex_ce.Def_Formalism_WachLatticeTwists_LatticeDualFibres_PropLocContOfLattices
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_e3.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamificationTwoAndConjugationAtQAndD
import Theorems.hex_8d.hex_f1.Thm_Formalism_MainNotions_BlochKatoDuality_Br_dualS_lattice
import Theorems.hex_a4.hex_f1.Thm_Formalism_MainNotions_BlochKatoDuality_Br_isDual1_flip

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Module
open Formalism.NG (KO annih)
open Formalism Formalism.MainNotions Formalism.MainNotions.BlochKatoDuality
open Formalism.MainNotions.BlochKatoDuality.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O LL]
    [IsFractionRing O LL]
namespace Formalism.MainNotions.BlochKatoDuality.Br
theorem _root_.solution {A A' : GRep G Qp LL O} {LA : Lattice (O := O) A.ρ}
    {LA' : Lattice (O := O) A'.ρ} {P : A.V →ₗ[LL] A'.V →ₗ[LL] LL}
    (h : IsDualLat1 PD LA LA' P) : IsDualLat1 PD LA' LA P.flip := by
  refine ⟨isDual1_flip PD h.1, fun y => ?_⟩
  obtain ⟨_, h1, h2, h3⟩ := h.1
  have hL' : LA'.T = dualS P LA.T := by
    ext z
    exact h.2 z
  have hdd := (dualS_lattice P h1 h2 h3 LA.T LA.fg LA.span).2.2
  show y ∈ LA.T ↔ y ∈ dualS P.flip LA'.T
  rw [hL', hdd]
end Formalism.MainNotions.BlochKatoDuality.Br
