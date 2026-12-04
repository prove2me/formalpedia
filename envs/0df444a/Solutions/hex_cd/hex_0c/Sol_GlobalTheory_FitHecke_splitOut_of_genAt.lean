-- Prove2me | solution 1 for GlobalTheory.FitHecke.splitOut_of_genAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T04:32:55.329136+00:00
-- url     : https://prove2.me/submissions/a8ebbec9-b5cc-41f5-ba3f-43b0e79a1527

import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_f5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideMultiplicityFamily

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.FitHecke
variable {D : D7} {M : MtFam D}
namespace GlobalTheory.FitHecke
theorem _root_.solution (T : NormalizedLocalCompatibility D M) {j : ℕ} {w : D.what₂.places.Pl} {i : D.nd.Loc} (h : i ∈ D.nd.locs j w)
    {v : PlE D.host} {k : ℕ} (hg : GenAt D (D.what₂.places.resChar w) (T.B.Qc j w) v k) : SplitOut D.nd i v := by
  obtain ⟨-, e2⟩ := (D.nd.locs_mem j w i).1 h
  obtain ⟨hs, hl, hS, hQ, -, -⟩ := hg
  have hli : D.what₂.places.resChar w = D.nd.l i := by rw [← e2, D.nd.w_l]
  rw [hli] at hl hS
  refine ⟨hs, hl, fun h' => hS ((D.nd.S_def i v).1 h'), ?_⟩
  rw [T.Q_eq j w i h]; exact hQ
end GlobalTheory.FitHecke
