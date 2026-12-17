-- Prove2me | Theorems.hex_42.hex_7f.Thm_GlobalTheory_CMComm_commute_of_cyclic
-- name    : GlobalTheory.CMComm.commute_of_cyclic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:57:21.842487+00:00
-- url     : https://prove2.me/theorems/427f6feb-d7b8-5e79-8acc-9e0741463db6
-- title:
--   CMComm: commute of cyclic
-- statement:
--   The CMComm construction uses the commute of cyclic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateModuleGaloisImagesCommuteOfComplexMultiplica.lean#L20-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateModuleGaloisImagesCommuteOfComplexMultiplica.lean#L20-L81

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_fb.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardAbelianVarietyTorsionSepClosed
import Definitions.hex_fc.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeFiniteFinrank
import Definitions.hex_58.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearIndependentNumberFieldEndomorphismsTateModStatement
import Definitions.hex_da.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulMemSpanOrbitOfNumberFieldLatticeStatement
import Definitions.hex_d6.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateModuleGaloisImagesCommuteOfComplexMultiplica
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CMComm

theorem GlobalTheory.CMComm.commute_of_cyclic {l : ℕ} [Fact l.Prime] {T : Type} [AddCommGroup T] [Module ℤ_[l] T]
    [Module.IsTorsionFree ℤ_[l] T] {O : Type} [CommRing O] (ρ : O →+* Module.End ℤ_[l] T) (v : T) (c : ℤ_[l])
    (hc : c ≠ 0) (hv : ∀ t : T, c • t ∈ Submodule.span ℤ_[l] (Set.range fun a => ρ a v))
    (g h : Module.End ℤ_[l] T) (hg : ∀ a, g * ρ a = ρ a * g) (hh : ∀ a, h * ρ a = ρ a * h) :
    g * h = h * g := by sorry
