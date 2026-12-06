-- Prove2me | solution 1 for Formalism.L2.DIV.nb_loc
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:25:08.672563+00:00
-- url     : https://prove2.me/submissions/694cc4b7-7ed4-4e67-9f0a-f6e6472d83d1

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_21.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanLocalIff
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Theorems.hex_18.hex_15.Thm_Formalism_L2_DIV_localized_iInf
import Theorems.hex_8b.hex_81.Thm_Formalism_L2_DIV_nb_at_closed
import Theorems.hex_1d.hex_19.Thm_Formalism_L2_DIV_nb_at_comm
import Theorems.hex_4e.hex_0a.Thm_Formalism_L2_DIV_nb_indep
import Theorems.hex_31.hex_95.Thm_Formalism_L2_DIV_nb_mem_at
import Theorems.hex_63.hex_d0.Thm_Formalism_L2_DIV_nb_transLat_eq
import Theorems.hex_77.hex_4b.Thm_Formalism_L2_DIV_polyAction_mul
import Theorems.hex_b9.hex_d6.Thm_P2M_Formalism_L2_DIV_polyAction_one__f4d3cf3e4198
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix Pointwise
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
local notation "Ow" => Formalism.L2.Col.Ow
theorem solution {lam : ι → DomWeight n} {T : Submodule (𝓞 K) (Pol K ι n)} (hT : NbStab lam T) (hc : NbComm lam T)
    (M : ι → Submodule (𝓞 K) (Fin n → K)) (hM : ∀ τ, Submodule.IsLattice K (M τ))
    (w : HeightOneSpectrum (𝓞 K)) (B : ι → GL (Fin n) K) (hB : ∀ τ, IsBasisAt w (M τ) (B τ)) :
    Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (transLat lam T M) =
      (Formalism.HermitianLatticesTheory.localization₂ w.asIdeal T).map ((actP lam B).restrictScalars (𝓞 K)) := by
  obtain ⟨e, he, h1, h2⟩ := nb_at_comm hc M hM
  rw [nb_transLat_eq, localized_iInf (nbAt lam T M) (nabStd K lam) e he (nb_at_closed lam T M) h1 h2 w]
  ext F
  rw [nb_mem_at]
  constructor
  · intro h
    refine ⟨actP lam B⁻¹ F, h B hB, ?_⟩
    rw [LinearMap.coe_restrictScalars, ← polyAction_mul, mul_inv_cancel, polyAction_one₂]
  · rintro ⟨F0, hF0, rfl⟩ B' hB'
    refine nb_indep hT w M B B' hB hB' _ ?_
    rw [LinearMap.coe_restrictScalars, ← polyAction_mul, inv_mul_cancel, polyAction_one₂]
    exact hF0
