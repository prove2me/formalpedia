-- Prove2me | Theorems.hex_28.hex_01.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Fl_exists_local_basis_cm_order_locBasis__481601ef23ff
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Fl_exists_local_basis_cm_order_locBasis__481601ef23ff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:47:52.780465+00:00
-- url     : https://prove2.me/theorems/2801f11b-9d5b-52f7-bebe-7155c9916fc2
-- title:
--   P2 M Global Theory Companion Theory Ar Fl exists local basis cm order loc Basis  481601ef23ff: P2 M Global Theory Companion Theory Ar Fl exists local basis cm order loc Basis  481601ef23ff
-- statement:
--   The P2 M Global Theory Companion Theory Ar Fl exists local basis cm order loc Basis  481601ef23ff construction uses the P2 M Global Theory Companion Theory Ar Fl exists local basis cm order loc Basis  481601ef23ff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/DOkBasis.lean#L149-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/DOkBasis.lean#L149-L175

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_9a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IntegersOfCmFieldConjStructure
import Definitions.hex_1e.hex_ea.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_DOkBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Fl.exists_local_basis_cm_order
variable (R : Type) [CommRing R] [IsDomain R] [CharZero R] (ℓ : ℕ) (hℓ : ℓ.Prime)
include hℓ

theorem P2M_GlobalTheory_CompanionTheory_Ar_Fl_exists_local_basis_cm_order_locBasis__481601ef23ff [IsDedekindDomain R] [Module.Finite ℤ R] {M : Type} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.IsTorsionFree R M] : ∃ b : Fin (Module.finrank R M) → M, IsLocBasis R ℓ b := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Fl».«exists_local_basis_cm_order».«locBasis'» := P2M_GlobalTheory_CompanionTheory_Ar_Fl_exists_local_basis_cm_order_locBasis__481601ef23ff
