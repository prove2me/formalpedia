-- Prove2me | Theorems.hex_43.hex_08.Thm_GlobalTheory_FieldPair_effAt_etTower
-- name    : GlobalTheory.FieldPair.effAt_etTower
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:35:51.039962+00:00
-- url     : https://prove2.me/theorems/43080344-4602-53ca-9382-51ad649fda85
-- title:
--   Field Pair: eff At et Tower
-- statement:
--   The Field Pair construction uses the eff At et Tower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundaryEffectiveUpEtaleTowerNormalLocal.lean#L21-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundaryEffectiveUpEtaleTowerNormalLocal.lean#L21-L76

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_19.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrPlaceCentreOnBaseOfEtaleTowerOverNormalLocalStatement
import Definitions.hex_09.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrPlaceOrdEqAlongEtaleTowerStatement
import Definitions.hex_2b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrderDifferentialFormEtTowerStatement
import Definitions.hex_ae.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormOrderWedgeEqOfEtaleTowerHeightOnePrimeStatement
import Definitions.hex_f8.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFreeGenTopFormEtaleTowerTranscendenceBasisStatement
import Definitions.hex_1e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryEffectiveUpEtaleTowerNormalLocal
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldPair

theorem GlobalTheory.FieldPair.effAt_etTower : ∀ {K L : Type} [Field K] [Field L] (cK : ℂ →+* K) (cL : ℂ →+* L) (n r : ℕ) (R : Subring K) (T : Subring L)
    (ι : R →+* T) (ψ : T →+* R) (τ : Fin r → T) (x : Fin n → R) (φ : R →₀ ℚ) (θ : T →₀ ℚ),
  IsEtTower cK R cL T ι ψ τ → TrBasis cK (fun i => (x i : K)) → (∀ g ∈ φ.support, g ≠ 0) →
  (∀ g ∈ θ.support, (g : L) ≠ 0 ∧ 0 ≤ θ g) →
  EffAt cK n R (dForm cK (fun i => (x i : K))) (Finsupp.mapDomain (fun g : R => (g : K)) φ) →
  EffAt cL (r + n) T (dForm cL (Fin.append (fun i => (τ i : L)) (fun i => (ι (x i) : L))))
    (Finsupp.mapDomain (fun g : R => (ι g : L)) φ + Finsupp.mapDomain (fun g : T => (g : L)) θ) := by sorry
