-- Prove2me | Theorems.hex_05.hex_ca.Thm_PositivityTheory_ThKG_Loc_Iwa_core
-- name    : PositivityTheory.ThKG.Loc.Iwa.core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T00:43:54.860633+00:00
-- url     : https://prove2.me/theorems/05ca642d-f5a7-5874-a9e0-50b1fa4500d0
-- title:
--   Iwa: core
-- statement:
--   The Iwa construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/UnramifiedCohomology/MemLineStab.lean#L70-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/UnramifiedCohomology/MemLineStab.lean#L70-L113

import Definitions.hex_f2.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaIsotropicStabiliserSplitPlace
import Definitions.hex_b8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaIsotropicStabilizerInertPlace
import Definitions.hex_b0.hex_8d.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_MemLineStab
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_13.hex_98.Thm_GlobalTheory_InertDoubleCoset_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Iwa
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {v : HeightOneSpectrum (𝓞 F)}

theorem PositivityTheory.ThKG.Loc.Iwa.core (hσ : IsCMExt F E σ) {c : 𝓞 E} (hc : (c : E) + σ c = 1) (hJ : IsHermND σ J)
    (L : Submodule (𝓞 E) (Fin n → E)) [Submodule.IsLattice E L] (hv : GlobalTheory.IndefiniteRowSideFullHecke.UnitaryLatticeOrthogonal.UnramAt F E v)
    (hsi : Nonempty (E →ₐ[F] Fv F v) ∨ ∃ w, Formalism.UG.IsInertAt F E v w) (hL : IsSelfDualAt σ J L v) {x : Fin n → E}
    (hx : x ≠ 0) (h0 : ((fun i => σ (x i)) ᵥ* J) ⬝ᵥ x = 0) (g : GLoc σ J v) :
    ∃ q k : GLoc σ J v, emb σ J v q ∈ lineStab σ J x ∧ k ∈ stabLoc σ J L v ∧ g = q * k := by sorry
