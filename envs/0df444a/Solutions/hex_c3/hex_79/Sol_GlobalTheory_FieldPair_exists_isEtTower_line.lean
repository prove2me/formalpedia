-- Prove2me | solution 1 for GlobalTheory.FieldPair.exists_isEtTower_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:15:54.011952+00:00
-- url     : https://prove2.me/submissions/84fe8be6-4894-465f-b59e-69a35ffd28ce

import Mathlib
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_bc.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DominatesIffIsLocalHom
import Theorems.hex_17.hex_8b.Thm_GlobalTheory_FieldPair_PolyTower_coord_ne_zero
import Theorems.hex_56.hex_dc.Thm_GlobalTheory_FieldPair_IsEtTower_poly
import Theorems.hex_87.hex_4a.Thm_GlobalTheory_FieldPair_IsEtTower_nonUnit_coord
import Theorems.hex_25.hex_3f.Thm_GlobalTheory_FieldPair_IsEtTower_ratRes
import Theorems.hex_d7.hex_35.Thm_GlobalTheory_FieldPair_isLocModel_self
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldPair
variable {k K L : Type} [Field k] [Field K] [Field L]
namespace GlobalTheory.FieldPair
theorem _root_.solution (k : Type) [Field k] :
    ∃ (L : Type) (_ : Field L) (cL : k →+* L) (T : Subring L) (ι : (⊤ : Subring k) →+* T)
      (ψ : T →+* (⊤ : Subring k)) (τ : Fin 1 → T),
      IsEtTower (RingHom.id k) ⊤ cL T ι ψ τ ∧ τ 0 ≠ 0 ∧ NonUnit T (τ 0) ∧ RatRes cL T ∧
        Dominates cL T ⊤ := by
  haveI : IsLocalRing (⊤ : Subring k) := (isLocModel_self (k := k)).isLocalRing
  have hn : IsIntegrallyClosed (⊤ : Subring k) :=
    IsIntegrallyClosed.of_equiv (Subring.topEquiv (R := k)).symm
  have h := IsEtTower.poly (isLocModel_self (k := k)) hn 1
  refine ⟨_, _, _, _, _, _, _, h, PolyTower.coord_ne_zero _ _ 0, h.nonUnit_coord 0,
    h.ratRes fun x _ => ⟨x, trivial, Or.inl (sub_self x)⟩, fun f _ => ⟨h.top.const_mem f, ?_⟩⟩
  rintro ⟨_, rfl | hf⟩
  · exact ⟨h.top.const_mem 0, Or.inl (map_zero _)⟩
  · exact (hf trivial).elim
end GlobalTheory.FieldPair
