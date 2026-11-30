-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FMX.Graph.coordTie_seg_xb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:58:33.073282+00:00
-- url     : https://prove2.me/submissions/dcf000c1-63ae-4859-ab81-a8ad706620ae

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_83.hex_94.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameCoeffsRegularInChart
import Definitions.hex_d5.hex_53.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsJoinBlocksStatement
import Definitions.hex_e6.hex_75.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DetT
import Definitions.hex_9e.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameChangeDeterminant
import Theorems.hex_d3.hex_ca.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_Graph_coordTie_seg_equiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.Graph
variable {Ψ : Type} [Fintype Ψ] {p q : ℕ}
variable {Ω : Type} [Field Ω] {n : Ψ ⊕ Ψ → ℕ}
variable {K₀ : Type} [Fintype K₀] {J₀ : K₀ → Type} [∀ k, Fintype (J₀ k)]
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.Graph
theorem _root_.solution {X : Scheme.{0}} (ξ : Spec (CommRingCat.of Ω) ⟶ X)
    (A : ∀ s, Matrix (Fin (n s)) (Fin (rk Ψ p q s)) Ω) (x₀ : (Σ k, J₀ k) → Ω)
    (h : CoordTie ℤ ξ (seg x₀))
    (hw : ∀ (t : FullStep Ψ p q) (P : Cpt ξ), ∃ J, InChart ξ
      (fun J : fullIx n t => ((A t.1.1).submatrix J (Fin.castLE t.1.2.2)).det) J P) :
    CoordTie ℤ ξ (seg (xb (p := p) (q := q) A x₀)) := by
  classical
  haveI : Fintype (FullStep Ψ p q) := Fintype.ofFinite _
  exact coordTie_seg_equiv (baseEquiv Ψ p q K₀) (baseIxEquiv n) x₀ (fullMinor A) _
    (fun _ _ => rfl) (fun _ _ => rfl) h hw
end GlobalTheory.CompanionTheory.Ar.PB.FMX.Graph
