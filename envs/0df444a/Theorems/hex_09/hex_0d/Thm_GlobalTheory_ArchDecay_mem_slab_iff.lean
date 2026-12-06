-- Prove2me | Theorems.hex_09.hex_0d.Thm_GlobalTheory_ArchDecay_mem_slab_iff
-- name    : GlobalTheory.ArchDecay.mem_slab_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:57:13.261899+00:00
-- url     : https://prove2.me/theorems/090d14de-698b-5770-95de-2444832a39c8
-- title:
--   Arch Decay: mem slab iff
-- statement:
--   The Arch Decay construction uses the mem slab iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanSlabOpenUnitCubeHaarPosFinite.lean#L45-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanSlabOpenUnitCubeHaarPosFinite.lean#L45-L75

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_86.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordAppend
import Definitions.hex_c9.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousMixedSymm
import Definitions.hex_76.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSlabOpenUnitCubeHaarPosFinite
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct NNReal Matrix ENNReal
open scoped Classical
open GlobalTheory.ArchDecay
noncomputable section
open GlobalTheory GlobalTheory.ArchDecay
variable (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ]

theorem GlobalTheory.ArchDecay.mem_slab_iff (m : ℕ) (hm : 0 < m) (w : κ → AF F) :
    w ∈ slab F κ m ↔ ∀ i, algebraMap F (Af F) ((m : F)⁻¹) * (w i).2 ∈ intFin F := by sorry
