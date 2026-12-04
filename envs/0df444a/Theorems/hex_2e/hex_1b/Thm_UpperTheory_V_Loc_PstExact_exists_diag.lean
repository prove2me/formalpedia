-- Prove2me | Theorems.hex_2e.hex_1b.Thm_UpperTheory_V_Loc_PstExact_exists_diag
-- name    : UpperTheory.V.Loc.PstExact.exists_diag
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:12:39.866644+00:00
-- url     : https://prove2.me/theorems/2e1bd0e9-ded3-53e6-8d19-ea71779b3fbd
-- title:
--   Pst Exact: exists diag
-- statement:
--   The Pst Exact construction uses the exists diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/PstExact.lean#L303-L323
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/PstExact.lean#L303-L323

import Definitions.hex_57.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalGaloisRepInducedMatches
import Definitions.hex_c8.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DpstRankLeDimension
import Definitions.hex_f9.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamRepresentationTensorComparison
import Definitions.hex_04.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicHodgePropertiesConjInvariant
import Definitions.hex_30.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_PstExact
import Theorems.hex_00.hex_c9.Thm_GlobalTheory_WeilDeligne_Unram_exists_diag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.Pst
  GlobalTheory.WeilDeligne TensorProduct Module GlobalTheory.Pst.DpstMap GlobalTheory.Pst.DmapNonzero
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.PstExact
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} (T : LocTied l P AI) (ι : Om l ≃+* ℂ)
  {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
  (Bw : LocBridge l E Ω (Dec (F := E) A) O) (h : IsPlaceOver A w) (hj : Induces Bw) {LL : FinExt l}

theorem UpperTheory.V.Loc.PstExact.exists_diag {n : ℕ} {r : ↥(Dec (F := E) A) →* GL (Fin n) (Om l)}
    {c : Fin n → ↥(Dec (F := E) A) →* GL (Fin 1) (Om l)} (hc : ∀ g i, (r g).val i i = (c i g).val 0 0)
    {r₂ : ↥(Dec (F := E) A) →* GL (Fin n) ↥LL.1} (hm : IsModel Bw r LL r₂) :
    ∃ c₂ : Fin n → ↥(Dec (F := E) A) →* GL (Fin 1) ↥LL.1, (∀ i, IsModel Bw (c i) LL (c₂ i)) ∧
      ∀ g i, (r₂ g).val i i = (c₂ i g).val 0 0 := by sorry
