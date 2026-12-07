-- Prove2me | Theorems.hex_0e.hex_2a.Thm_GlobalTheory_PZ_PeriodVector_exists_dcris
-- name    : GlobalTheory.PZ.PeriodVector.exists_dcris
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:48:31.050501+00:00
-- url     : https://prove2.me/theorems/0e2a3593-9d3c-5b71-a6dd-2aea070210c5
-- title:
--   Period Vector: exists dcris
-- statement:
--   The Period Vector construction uses the exists dcris property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IterateFinrank.lean#L321-L359
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IterateFinrank.lean#L321-L359

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_a8.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEmbOfFixed
import Definitions.hex_9f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrobeniusPeriodRingInjective
import Definitions.hex_f1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusIsDomainBdRIsField
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_fb.hex_d5.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisIncl
import Definitions.hex_82.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IterateFinrank
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.AinfK GroundTheory.LocalField.FormalGroup GlobalTheory.AcrisK
open GlobalTheory.BKReal GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PZ GlobalTheory.PZ.PeriodVector
variable {F K B : Type} [Field F] [Field K] [CommRing B] [Algebra F K] [Algebra F B]

theorem GlobalTheory.PZ.PeriodVector.exists_dcris {G E D : Type} [Group G] [Field E] [Algebra F E] [Algebra E K] [IsScalarTower F E K]
    [CommRing D] [Algebra E B] [IsScalarTower F E B] [Algebra F D] [Algebra E D] [Algebra K D]
    [IsScalarTower F K D] [IsScalarTower E K D] [IsScalarTower F E D] (PD : PeriodData G F E K B D)
    (hfix : ∀ x, PD.σ x = x → ∃ c : F, algebraMap F E c = x) (χ : G →* Kˣ)
    (ρ : Representation K G (Fin 1 → K)) (hρ : ∀ g, ρ g = (((χ g)⁻¹ : Kˣ) : K) • LinearMap.id) (π : K)
    (v : K ⊗[F] B) (hv0 : v ≠ 0) (hvc : ∀ c : E, ((1 : K) ⊗ₜ[F] algebraMap E B c) * v = algebraMap E K c • v)
    (h1 : Algebra.TensorProduct.map (AlgHom.id F K) (PD.φ ^ Module.finrank F E) v = π • v)
    (h2 : ∀ g, Algebra.TensorProduct.map (AlgHom.id F K) ((PD.actB g).toAlgHom.restrictScalars F) v =
      (χ g : K) • v) :
    ∃ e ∈ Dcris PD ρ, (φVB PD (LL := K) (V := Fin 1 → K) ^ Module.finrank F E) e = π • e ∧
      Module.finrank K ↥(Submodule.span K (Set.range fun c : E =>
        mulVB (Qp := F) (K₀ := E) (B := B) (LL := K) (V := Fin 1 → K) c e)) = Module.finrank F E := by sorry
