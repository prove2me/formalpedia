-- Prove2me | solution 1 for GlobalTheory.Pst.isPotCrysW_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:15:59.210493+00:00
-- url     : https://prove2.me/submissions/cd447bbe-2a06-459e-9e3b-15ce2eb13732

import Mathlib
import Definitions.hex_df.hex_26.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalLetter
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne
open GlobalTheory GlobalTheory.Pst
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) (ι : Om l ≃+* ℂ)
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
variable (pl : HeightOneSpectrum (𝓞 E) → ValuationSubring Ω)
  (br : ∀ w : HeightOneSpectrum (𝓞 E), w ∈ placesOver E l → LocBridge l E Ω (Dec (F := E) (pl w)) O)
  {a : ℕ} (r : G E Ω →* GL (Fin a) (Om l))
namespace GlobalTheory.Pst
theorem _root_.solution {w : HeightOneSpectrum (𝓞 E)} (hw : w ∈ placesOver E l) :
    IsPotCrysW P pl br r w ↔ IsPotCrysAt P (br w hw) (resDec pl r w) := ⟨fun ⟨_, h⟩ => h, fun h => ⟨hw, h⟩⟩
end GlobalTheory.Pst
