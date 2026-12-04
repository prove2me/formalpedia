-- Prove2me | solution 1 for GlobalTheory.Pst.IsInduced.norm_lt_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:41:00.09857+00:00
-- url     : https://prove2.me/submissions/1749c4b7-7cbd-4613-9158-cbd580a77723

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_de.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemFiniteCocyclesIffBcrisTensorCoboundary
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Theorems.hex_61.hex_7d.Thm_GlobalTheory_Pst_norm_algHom_finExt
import Theorems.hex_d0.hex_2b.Thm_GlobalTheory_Pst_Induces_valuation_lt_one_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.CoeffExt
open Formalism.MainNotions.N (mapRep iotaOQ LocTie)
open GlobalTheory GlobalTheory.Pst
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
variable {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
variable [NumberField E]
omit [NumberField E]
namespace GlobalTheory.Pst
namespace IsInduced
theorem _root_.solution {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
    {Bw : LocBridge l E Ω (Dec (F := E) A) O} (h : IsPlaceOver A w) (hj : Induces Bw) {τ : E →+* Om l}
    {L : FinExt l} {τ' : ↥Bw.Kw.1 →ₐ[ℚ_[l]] ↥L.1} (hτ : IsInduced Bw τ τ') (x : 𝓞 E) :
    ‖τ x‖ < 1 ↔ x ∈ w.asIdeal := by
  rw [hτ, norm_algHom_finExt, ← h x, hj.valuation_lt_one_iff]
end IsInduced
end GlobalTheory.Pst
