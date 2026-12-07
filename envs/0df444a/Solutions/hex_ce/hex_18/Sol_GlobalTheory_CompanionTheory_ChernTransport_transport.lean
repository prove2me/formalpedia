-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ChernTransport.transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T18:36:15.864739+00:00
-- url     : https://prove2.me/submissions/7a3ef24d-82bb-4227-bd12-99cfee071ff6

import Mathlib
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_f1.hex_8c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsPresents_abafc9138d90d841
import Definitions.hex_75.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemEqnSetOmegaCoeff
import Definitions.hex_9c.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChernIntegralPresentationTransfer
import Theorems.hex_0a.hex_9b.Thm_GlobalTheory_CompanionTheory_ChernTransport_exists_transport
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_fd.hex_06.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_exists_transport


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace MeasureTheory Set Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.L2DbarEstimates (V cHess)
open GlobalTheory GlobalTheory.Points GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.Published.ArDegreeModel GlobalTheory.ChartGlue GlobalTheory.ProjVar.Var
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChernTransport
variable {Y : Var ℂ} {Δ : Y.Dv} {L L' : LB Y.X} {r : L.ι → Y.Fnˣ} {r' : L'.ι → Y.Fnˣ}
namespace GlobalTheory.CompanionTheory.ChernTransport
theorem _root_.solution : ∀ (Y : Var ℂ) (Δ : Y.Dv) (L L' : LB Y.X) (r : L.ι → Y.Fnˣ) (r' : L'.ι → Y.Fnˣ),
    Presents Δ L r → Presents Δ L' r' → ∀ φ : Weight Y.str (RingHom.id ℂ) L, φ.IsCInf →
      ∃ ψ : Weight Y.str (RingHom.id ℂ) L', ψ.IsCInf ∧
        ψ.chernInt Y.dim Set.univ (fun _ => 1) = φ.chernInt Y.dim Set.univ (fun _ => 1) := by
  intro Y Δ L L' r r' hp hp' φ hφ
  exact exists_transport hp hp' φ hφ
end GlobalTheory.CompanionTheory.ChernTransport
