-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TorusModel.not_killsOver_mu_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:58:07.470926+00:00
-- url     : https://prove2.me/submissions/f4fb5125-43dc-4464-bc78-e03c0556054d

import Mathlib
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_6f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitTorusPointsMulEquiv
import Definitions.hex_fa.hex_fc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLieLieModel
import Theorems.hex_35.hex_2f.Thm_GlobalTheory_CompanionTheory_Ar_TorusModel_killsOver_id_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TorusModel
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {S : Scheme.{0}} {X : Type} [AddCommGroup X]
namespace GlobalTheory.CompanionTheory.Ar.TorusModel
theorem _root_.solution (b : Sp (ZMod 2) ⟶ S) :
    ¬ KillsOver (𝟙 (splitTorus S ℤ)) (nsmulAddMonoidHom (α := ℤ) 2).range b := by
  rw [killsOver_id_iff]
  intro h
  obtain ⟨n, hn⟩ : (1 : ℤ) ∈ (nsmulAddMonoidHom (α := ℤ) 2).range := h ▸ trivial
  have : 2 * n = 1 := by simpa using hn
  omega
end GlobalTheory.CompanionTheory.Ar.TorusModel
