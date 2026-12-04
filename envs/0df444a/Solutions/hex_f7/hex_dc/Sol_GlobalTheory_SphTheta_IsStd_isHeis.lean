-- Prove2me | solution 1 for GlobalTheory.SphTheta.IsStd.isHeis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:55.446958+00:00
-- url     : https://prove2.me/submissions/0d3c7af9-7000-4320-a496-8e1e6b3f95d8

import Mathlib
import Definitions.hex_ad.hex_b9.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SphericalThetaInertPlace
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_2f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsHeisTrivial
import Definitions.hex_18.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryGl1UnitValuation
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
import Theorems.hex_4a.hex_39.Thm_GlobalTheory_SphTheta_isHeis_of
import Theorems.hex_1d.hex_36.Thm_Formalism_FrobeniusOrbits_Principal_pairing
import Theorems.hex_93.hex_ef.Thm_GlobalTheory_Hk3_LatModel_v_two


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SphTheta
open Matrix Formalism.UG GlobalTheory.Hk3 GlobalTheory.FinWeil
variable {L : Type} [Field L]
variable [Valued L (WithZero (Multiplicative ℤ))]
variable {M : Type} [AddCommGroup M] [Module ℂ M]
variable {ϖ : L} {σ : L →+* L} {q : ℕ} {δ : L} {ψ : AddChar L ℂ} {n n' : ℕ}
variable {ρ : Matrix (Fin n') (Fin n) L → Module.End ℂ M} {ω : GU σ n × GU σ n' →* Module.End ℂ M} {s : M}
namespace GlobalTheory.SphTheta
namespace IsStd
theorem _root_.solution (h : IsStd ϖ σ q δ ψ ρ ω s) : IsHeis (intConj h.1.unr.2.1) (half h.v_two) (pairing σ δ ψ) ρ :=
  isHeis_of h.1.unr.1 h.1.unr.2.1 h.v_two h.1.delta.2 h.1.rho_zero h.1.rho_mul
end IsStd
end GlobalTheory.SphTheta
