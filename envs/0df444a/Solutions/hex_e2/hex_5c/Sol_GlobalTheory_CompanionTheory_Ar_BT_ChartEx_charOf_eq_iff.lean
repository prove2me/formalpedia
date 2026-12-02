-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.ChartEx.charOf_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:24:16.590165+00:00
-- url     : https://prove2.me/submissions/c35c5478-0687-410e-927a-2b62c5a6890a

import Mathlib
import Definitions.hex_1d.hex_60.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HTChartExists
import Definitions.hex_4c.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFunctionalMulStatement
import Definitions.hex_25.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeTateLatticeBaseChangePairingStatement
import Definitions.hex_63.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsHodgeTateFunctionalStatement
import Definitions.hex_b4.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteBaseChangeStatement
import Definitions.hex_b9.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFunctionalEndomorphismStatement
import Definitions.hex_c5.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFunctionalUniqueStatement
import Definitions.hex_6f.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HTChartExistsHolds
import Theorems.hex_07.hex_7f.Thm_GlobalTheory_CompanionTheory_Ar_BT_ChartEx_hom_ext_of_surj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.ChartEx
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
variable {R : Type} [CommRing R] {E : Type} [Field E] [NumberField E] {N : ℕ} {T : Type} [CommGroup T]
variable (m : ℕ) [NeZero m] (ζ : Rˣ) (hζ : ζ ^ m = 1) (π : Multiplicative (Fin N → 𝓞 E) →* T)
    (hπ : Function.Surjective π) (hker : ∀ y, π (Multiplicative.ofAdd y) = 1 ↔ ∃ y', y = m • y')
    (e : (Fin N → 𝓞 E) →+ (Fin N → 𝓞 E) →+ ZMod m)
omit [NeZero m]
namespace GlobalTheory.CompanionTheory.Ar.BT.ChartEx
theorem _root_.solution (π : Multiplicative (Fin N → 𝓞 E) →* T)
    (hπ : Function.Surjective π) (χ χ' : T →* Rˣ) (h : ∀ z, χ (π (Multiplicative.ofAdd z)) = χ' (π (Multiplicative.ofAdd z))) :
    χ = χ' :=
  hom_ext_of_surj π hπ χ χ' fun z => h (Multiplicative.toAdd z)
end GlobalTheory.CompanionTheory.Ar.BT.ChartEx
