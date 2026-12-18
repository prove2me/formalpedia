-- Prove2me | Theorems.hex_3d.hex_90.Thm_P2M_GlobalTheory_Dieu_Glue_rig_split__6423a7564370
-- name    : P2M_GlobalTheory_Dieu_Glue_rig_split__6423a7564370
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T02:27:56.303388+00:00
-- url     : https://prove2.me/theorems/3d9009b2-47bf-518b-b99e-593f98a7d26f
-- title:
--   P2 M Global Theory Dieu Glue rig split  6423a7564370: P2 M Global Theory Dieu Glue rig split  6423a7564370
-- statement:
--   The P2 M Global Theory Dieu Glue rig split  6423a7564370 construction uses the P2 M Global Theory Dieu Glue rig split  6423a7564370 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDieudonneFunctorGluedConnectedEtale.lean#L62-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDieudonneFunctorGluedConnectedEtale.lean#L62-L66

import Mathlib
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_11.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KatzEtDualOfIso
import Definitions.hex_bc.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsConnIsEtSplitting
import Definitions.hex_62.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomEqZeroOfIsConnOfIsEt
import Definitions.hex_0e.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedExtensionPullbackAddAndPrimeSmulId
import Definitions.hex_fa.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearHomConnectedFactorThroughPartStatement
import Definitions.hex_14.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearHomEtaleFactorThroughPartStatement
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDieudonneFunctorGluedConnectedEtale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Dieu
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Dieu GlobalTheory.Dieu.Glue
variable {p : ℕ}
variable [Fact p.Prime] {P : ∀ (k : Type) [CommRing k], PDivGroup p k → Prop} (B : Base p P)
  {k : Type} [Field k] [CharP k p] [PerfectRing k p]

theorem P2M_GlobalTheory_Dieu_Glue_rig_split__6423a7564370 {G G₀ G₁ : PDivGroup p k} (i₁ : G₁ ⟶ G) (q₀ : G ⟶ G₀) (q₁ : G ⟶ G₁)
    (h₁ : i₁ ≫ q₁ = 𝟙 G₁) (z : i₁ ≫ q₀ = 0) (r₀ : G₀.RigExt) (r₁ : G₁.RigExt) :
    rigExtMap i₁ (rigExtMap q₀ r₀ + rigExtMap q₁ r₁) = r₁ := by sorry

alias «GlobalTheory».«Dieu».«Glue».«rig_split₁» := P2M_GlobalTheory_Dieu_Glue_rig_split__6423a7564370
