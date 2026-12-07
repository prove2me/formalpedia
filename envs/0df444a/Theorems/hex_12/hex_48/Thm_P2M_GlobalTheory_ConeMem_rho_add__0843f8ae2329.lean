-- Prove2me | Theorems.hex_12.hex_48.Thm_P2M_GlobalTheory_ConeMem_rho_add__0843f8ae2329
-- name    : P2M_GlobalTheory_ConeMem_rho_add__0843f8ae2329
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:10:34.857416+00:00
-- url     : https://prove2.me/theorems/124897e9-5437-58d4-9926-ecc9881c5461
-- title:
--   P2 M Global Theory Cone Mem rho add  0843f8ae2329: P2 M Global Theory Cone Mem rho add  0843f8ae2329
-- statement:
--   The P2 M Global Theory Cone Mem rho add  0843f8ae2329 construction uses the P2 M Global Theory Cone Mem rho add  0843f8ae2329 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAStabilizerIntegralUnfold.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAStabilizerIntegralUnfold.lean#L26-L30

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9d.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatFiniteAdelesMemSpanRestrictedProdu
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_ec.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarEigenTripleStatement
import Definitions.hex_e0.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerHaarEigenStatement
import Definitions.hex_70.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerHaarUnfoldingStatement
import Definitions.hex_b5.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerIntegralUnfold
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ConeMem
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_ConeMem_rho_add__0843f8ae2329 {n d : ℕ} {X : Spc F E n} {W : Spc F E d} {σ : E →ₐ[F] E} (M : Model σ X W) (ψ : AddChar (AF F) ℂ)
    (w : Matrix (Fin n) (Fin d) (AE F E)) (a b : (Fin n × Fin d → AF F) → ℂ) :
    M.co.rho ψ w (a + b) = M.co.rho ψ w a + M.co.rho ψ w b := by sorry

alias «GlobalTheory».«ConeMem».«rho_add'» := P2M_GlobalTheory_ConeMem_rho_add__0843f8ae2329
