-- Prove2me | Theorems.hex_1c.hex_7f.Thm_P2M_GlobalTheory_OrbitIsoBasis_form_mulVec__181905e6d0c3
-- name    : P2M_GlobalTheory_OrbitIsoBasis_form_mulVec__181905e6d0c3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:29:57.30931+00:00
-- url     : https://prove2.me/theorems/1c7f6fd5-c8bb-5044-a8f3-849af3fc374a
-- title:
--   P2 M Global Theory Orbit Iso Basis form mul Vec  181905e6d0c3: P2 M Global Theory Orbit Iso Basis form mul Vec  181905e6d0c3
-- statement:
--   The P2 M Global Theory Orbit Iso Basis form mul Vec  181905e6d0c3 construction uses the P2 M Global Theory Orbit Iso Basis form mul Vec  181905e6d0c3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubleCosetOrbitNonsingular.lean#L46-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubleCosetOrbitNonsingular.lean#L46-L51

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ae.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspW
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegFamConst
import Definitions.hex_84.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelEisensteinDoubled_03f092312831c73b
import Definitions.hex_25.hex_34.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelWeilAnisotropicHermitian_e6c9af4f652c6ec5
import Definitions.hex_cc.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleCosetOrbitNonsingular
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.OrbitIsoBasis
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]

theorem P2M_GlobalTheory_OrbitIsoBasis_form_mulVec__181905e6d0c3 (σ : E →ₐ[F] E) {N : ℕ} (J G : Matrix (Fin N) (Fin N) E) (x y : Fin N → E) :
    form σ J (G *ᵥ x) (G *ᵥ y) = form σ (Gᵀ * J * G.map σ) x y := by sorry

alias «GlobalTheory».«OrbitIsoBasis».«form_mulVec'» := P2M_GlobalTheory_OrbitIsoBasis_form_mulVec__181905e6d0c3
