-- Prove2me | Theorems.hex_21.hex_da.Thm_UpperTheory_exists_gl_stdFst_eq_product_local
-- name    : UpperTheory.exists_gl_stdFst_eq_product_local
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:08:14.737636+00:00
-- url     : https://prove2.me/theorems/21da26eb-8b25-558e-a289-23a420f5c7fd
-- title:
--   Upper Theory: exists gl std Fst eq product local
-- statement:
--   The Upper Theory construction uses the exists gl std Fst eq product local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsGlStdFstEqProductLocal.lean#L72-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsGlStdFstEqProductLocal.lean#L72-L147

import Mathlib
import Definitions.hex_43.hex_44.Def_Development_AutomorphicArithmetic_LocalEmbeddings_FinMatchDefs
import Definitions.hex_50.hex_1e.Def_Development_AutomorphicArithmetic_DivisorFrames_MemIntAfAndInIdIffSplitComponents
import Definitions.hex_eb.hex_df.Def_Development_AutomorphicArithmetic_DivisorFrames_UnitCharIdempotentSumEqProdOverSplitPlaces
import Definitions.hex_1a.hex_53.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsGlStdFstEqProductLocal
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints GlobalTheory.Grid GlobalTheory.ChainFr GlobalTheory.SquareComm GlobalTheory.FinMatch
open scoped TensorProduct ComplexConjugate GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Classical
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model piW chrW unifAt latAtV At SInf)
open GlobalTheory.TripleRead (thO ptO)
open GlobalTheory.AdelicU (evFin splitPrime)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem UpperTheory.exists_gl_stdFst_eq_product_local :
    ∀ (D : D7) (e₀ : AE D) (S : Finset (HeightOneSpectrum (𝓞 D.host.E))), IsIdemSum e₀ S →
        ∀ (P : Finset (HeightOneSpectrum (𝓞 D.host.F))) (t : ∀ v : P, D.host.E →ₐ[D.host.F] Fv D.host.F v),
        (∀ v, v ∈ P ↔ ∃ w ∈ S, w.under (𝓞 D.host.F) = v) → (∀ v : P, splitPrime (t v) ∈ S) →
        ∀ (ν : (AE D)ˣ →* Circle) (c : HeightOneSpectrum (𝓞 D.host.E) → ℕ) (A WW : HSp D) (a' : ℕ) (hr : A.rank + a' = WW.rank)
          (βA : GL (Fin A.rank) (EAf D)) (βW : GL (Fin WW.rank) (EAf D)) (m : ∀ v : P, GL (Fin (A.rank + a')) (Fv D.host.F v)),
        (∀ v, (m v).1 = (βW.1.map (piF (t v))).submatrix (finCongr hr) (finCongr hr)) →
        ∃ g : ∀ v : P, GL (Fin A.rank) (Fv D.host.F v), ∀ x : WO A WW,
          GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle.stdFst ν e₀ (∏ w ∈ S, w.asIdeal ^ c w) A WW βA βW x =
            if IsHalf e₀ x then ∏ v : P, GlobalTheory.StdPairCone.stdA (chrW ν (t v)) (unifAt v.1) (c (splitPrime (t v))) A.rank a'
              ((g v).1 * (ptO (sgn true A).gram (finCongr hr) x).map (piW (t v)) * (GlobalTheory.SplitFlip.invT (m v)).1) else 0 := by sorry
