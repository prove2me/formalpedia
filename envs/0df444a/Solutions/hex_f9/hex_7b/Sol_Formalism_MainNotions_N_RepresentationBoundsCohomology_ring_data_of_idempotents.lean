-- Prove2me | solution 1 for Formalism.MainNotions.N.RepresentationBoundsCohomology.ring_data_of_idempotents
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:34:10.388442+00:00
-- url     : https://prove2.me/submissions/b0b8c7e5-abdc-4eca-b18c-6c45d8f1ce1c

import Definitions.hex_1e.hex_56.Def_Formalism_SharpRestriction_LevelLetterCocycles_DistinctEigenvalueCornerPerturbationOfBlocks
import Definitions.hex_b7.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingDataOfIdempotents
import Theorems.hex_05.hex_b4.Thm_Formalism_MainNotions_N_RepresentationBoundsCohomology_absIrr_of_res
import Theorems.hex_b7.hex_3e.Thm_Formalism_MainNotions_N_RepresentationBoundsCohomology_primHyp_of
import Theorems.hex_a2.hex_ed.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_Br_length_ccAt
import Theorems.hex_05.hex_1c.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_composite_of_chain_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.RepresentationBoundsCohomology
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Matrix Formalism.RepresentationBoundsCohomology.ringDataObjects Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities Formalism.NG
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) {i : N.Loc}
  (r : N.X i → (GE N →* GL (Fin R.nV) (N.O i)))
  (ρ : N.X i → (GE N →* GL (Fin R.r) (N.O i))) (π : N.X i)
namespace Formalism.MainNotions.N.RepresentationBoundsCohomology
theorem _root_.solution (hN : NormAt N r ρ π)
    (hG1 : ∀ (γ : GE N) (k : ℕ), (fun x : N.X i => ((rO N i r x γ).charpolyRev).coeff k) ∈ N.T i)
    (hres : Submodule.span (kk N i)
      (Set.range (mapM (IsLocalRing.residue (N.O i)) (rhoO N i ρ π))) = ⊤)
    (g0 : GE N) (eB e₁ s : N.X i → MatN N i)
    (hI : IdemHyp (N.O i) (N.T i) (repX N r) π (blk R) eB e₁)
    (hX : DistinctEigenvalueCornerPerturbation (N.O i) (N.T i) (repX N r) π R.t g0 eB s) :
    ∃ D : RingData (N.O i) (N.X i) (Fin R.nV) (GE N) R.t (blk R),
      RingDef (N.O i) (N.T i) (repX N r) π (chiU N i 1) (epsU N i) g0 eB e₁ s D ∧
      vcc (N.T i) (N.Z i : Set (N.X i)) (D.p D.π') =
        Module.length (N.O i) (N.O i ⧸ ccAt (N.T i) (N.Z i) π) ∧
      ∃ (_ : IsNoetherian D.R' D.R') (_ : ∀ x', IsScalarTower D.T' D.R' (EvalSp (N.O i) (Fin R.nV) D.R' x'))
        (_ : ∀ k, SMulCommClass D.R' (N.O i) (blockRestrictedRepresentationType (blk R) D.ρk k))
        (_ : ∀ k, IsScalarTower D.T' D.R' (blockRestrictedRepresentationType (blk R) D.ρk k))
        (_ : ∀ k, IsScalarTower (N.O i) D.R' (blockRestrictedRepresentationType (blk R) D.ρk k)),
        LocalToDisplayFree (N.O i) (N.X i) D.X' (N.T i) (N.Z i : Set (N.X i)) D.p (Fin R.nV) D.R' D.T'
          (GE N) D.r D.χ D.E D.e₁ D.δ D.π' R.t (one_le_letterBlockLength R) (blk R) D.ρk D.δO := by
  obtain ⟨D, hD, i1, i2, i3, i4, i5, hdisp⟩ := composite_of_chain_holds (N.O i) (N.X i) (N.T i) (Fin R.nV) (GE N) (repX N r) π
    R.t (one_le_letterBlockLength R) (blk R) (chiU N i 1) (epsU N i) (primHyp_of N r ρ π hN hG1)
    (absIrr_of_res N r ρ π hN hres) eB e₁ hI g0 s hX
  have hp : D.p D.π' = π := by
    obtain ⟨-, -, -, -, h, -⟩ := hD
    exact h
  refine ⟨D, hD, ?_, i1, i2, i3, i4, i5, hdisp _⟩
  rw [hp, Formalism.MainNotions.TruncatedSeriesCountingIdentities.Br.length_ccAt]
end Formalism.MainNotions.N.RepresentationBoundsCohomology
