-- Prove2me | solution 1 for GlobalTheory.LFCompare.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:17:53.69448+00:00
-- url     : https://prove2.me/submissions/9de33c80-5cae-445f-8feb-217cfb16dcff

import Mathlib
import Definitions.hex_65.hex_22.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPinsRec
import Definitions.hex_24.hex_84.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_CoefficientSpaceWeights
import Definitions.hex_5b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaLetterEquivConjugate
import Definitions.hex_78.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeneralLinearGroupCharEqOneOfDetEqOne
import Definitions.hex_65.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteNotIsUnitOneAddSmul
import Definitions.hex_8d.hex_53.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_EqZeroOfMul
import Definitions.hex_da.hex_43.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIoLFRecIff
import Theorems.hex_35.hex_28.Thm_GlobalTheory_LFCompare_exists_rep
import Theorems.hex_3b.hex_8f.Thm_GlobalTheory_LFCompare_letRep_unitary
import Theorems.hex_31.hex_a8.Thm_GlobalTheory_LFCompare_letRep_mem
import Theorems.hex_cd.hex_40.Thm_GlobalTheory_LFCompare_rhoM_coe
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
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
open GlobalTheory GlobalTheory.LFCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor NumberField MvPolynomial Formalism.BasicNotions Formalism.L2.Pj Formalism.L2.DIV
open GlobalTheory.IndefiniteRowSideFullHecke.CoefficientSpaceWeights
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {l : Level H} {Dw : Datum H} {c : Coeff l}
  {a : (E →+* ℂ) × ℕ → ℕ} {Ix : Type} [Fintype Ix]
variable {lam : Ix → DomWeight n} {io : VVc c lam →ₗ[c.F] MvPolynomial (LtN Dw n) c.F} {hw : VVc c lam}
  {cga : Matrix (Fin n) (Fin n) E → c.F} {nab0 : Submodule (𝓞 c.F) (VVc c lam)}
namespace GlobalTheory.LFCompare
theorem _root_.solution {emb : Ix → E →+* c.F}
    (h : IoLF (Dw := Dw) c a io (rhoM c emb lam) cga nab0 hw (pG (Dw := Dw) c a n)) :
    ∃ φ : GL (Fin n) E →* Module.End c.F (VVc c lam), (∀ g v, io (φ g v) = letRep n Dw c g (io v)) ∧
      ∀ γ (hγ : γᴴ * γ = 1) v, rhoVr emb lam (uGL γ hγ) v = cga γ • φ (uGL γ hγ) v := by
  obtain ⟨-, hinj, hrange, heq, -⟩ := h
  obtain ⟨φ, hφ⟩ := exists_rep io hinj (letRep n Dw c) fun g v => by
    rw [hrange]
    exact letRep_mem Dw c a g (hrange ▸ LinearMap.mem_range_self io v)
  refine ⟨φ, hφ, fun γ hγ v => hinj ?_⟩
  rw [map_smul io, hφ, letRep_unitary, ← heq γ hγ v]
  exact congrArg (fun f => io (f v)) (rhoM_coe emb lam (uGL γ hγ)).symm
end GlobalTheory.LFCompare
