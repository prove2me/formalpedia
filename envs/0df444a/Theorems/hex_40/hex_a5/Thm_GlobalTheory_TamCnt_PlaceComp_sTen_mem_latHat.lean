-- Prove2me | Theorems.hex_40.hex_a5.Thm_GlobalTheory_TamCnt_PlaceComp_sTen_mem_latHat
-- name    : GlobalTheory.TamCnt.PlaceComp.sTen_mem_latHat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:56:14.800991+00:00
-- url     : https://prove2.me/theorems/40a53277-e229-5675-a1ed-2b984bc32028
-- title:
--   Place Comp: s Ten mem lat Hat
-- statement:
--   The Place Comp construction uses the s Ten mem lat Hat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalHomMapsCongruenceSubgroup.lean#L67-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalHomMapsCongruenceSubgroup.lean#L67-L83

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_a3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecMemGenLatSmul
import Definitions.hex_ad.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocHomVal
import Definitions.hex_2d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalHomMapsCongruenceSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published
open GlobalTheory GlobalTheory.TamCnt GlobalTheory.TamCnt.PlaceComp
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {M : ℕ}

theorem GlobalTheory.TamCnt.PlaceComp.sTen_mem_latHat (v : HeightOneSpectrum (𝓞 F)) (L : Set (Fin M → E)) {y : Fin M → Fv F v ⊗[F] E}
    (hy : y ∈ compLat v L) : (fun i => sTen v (y i)) ∈ latHat F E L := by sorry
