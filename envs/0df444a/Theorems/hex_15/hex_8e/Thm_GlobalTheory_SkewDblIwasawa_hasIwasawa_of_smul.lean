-- Prove2me | Theorems.hex_15.hex_8e.Thm_GlobalTheory_SkewDblIwasawa_hasIwasawa_of_smul
-- name    : GlobalTheory.SkewDblIwasawa.hasIwasawa_of_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:04:13.210662+00:00
-- url     : https://prove2.me/theorems/158e0023-1d4c-50b5-95a7-26b495f2233f
-- title:
--   Skew Dbl Iwasawa: has Iwasawa of smul
-- statement:
--   The Skew Dbl Iwasawa construction uses the has Iwasawa of smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasIwasawaOfSmul.lean#L28-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasIwasawaOfSmul.lean#L28-L38

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
import Definitions.hex_75.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactAndIwasawaOf
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_14.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasIwasawaOfSmul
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
open GlobalTheory.Doubling GlobalTheory.ThK.DblKer
noncomputable section
open GlobalTheory GlobalTheory.SkewDblIwasawa

theorem GlobalTheory.SkewDblIwasawa.hasIwasawa_of_smul {F E : Type} [Field F] [Field E] [Algebra F E] {R : Type} [CommRing R] [Algebra F R]
    (σ : E →ₐ[F] E) {n : ℕ} (c : E) (hc : c ≠ 0) (Q : Matrix (Fin (n + n)) (Fin (n + n)) E)
    (S : Subgroup (GL (Fin (n + n)) (R ⊗[F] E)))
    (h : HasIwasawa σ (c • Q) (S.comap (GlobalTheory.AdelicU.matHom R σ (c • Q)))) :
    HasIwasawa σ Q (S.comap (GlobalTheory.AdelicU.matHom R σ Q)) := by sorry
