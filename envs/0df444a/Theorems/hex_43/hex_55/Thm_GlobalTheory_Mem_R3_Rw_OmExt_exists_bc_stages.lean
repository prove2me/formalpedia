-- Prove2me | Theorems.hex_43.hex_55.Thm_GlobalTheory_Mem_R3_Rw_OmExt_exists_bc_stages
-- name    : GlobalTheory.Mem.R3.Rw.OmExt.exists_bc_stages
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T12:14:08.175465+00:00
-- url     : https://prove2.me/theorems/435520a3-a9f0-50d4-b98e-bc751d4bc08a
-- title:
--   Om Ext: exists bc stages
-- statement:
--   The Om Ext construction uses the exists bc stages property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsBcStages.lean#L34-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsBcStages.lean#L34-L188

import Mathlib
import Definitions.hex_1b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCastMap
import Definitions.hex_49.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PinsMerge
import Definitions.hex_5e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapRowOfBaseTupleIdentityRowSpan
import Definitions.hex_54.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorValuedLiftFieldChange
import Definitions.hex_ea.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterIdeleCharacterMatchUnique
import Definitions.hex_22.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBcStages
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.Mem GlobalTheory.Mem.R3.Tr
open Formalism.IndefR.FWT Formalism.L2.Pj GlobalTheory.RealGeo GlobalTheory.OneMapAll GlobalTheory.FieldBC
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Rw.OmExt
set_option maxHeartbeats 4000000

theorem GlobalTheory.Mem.R3.Rw.OmExt.exists_bc_stages (X X' : Stages) (hP : X'.B.toPre = X.B.toPre) (hLL : Set.range X.B.embLL ⊆ Set.range X'.B.embLL)
    {G : Type} [Group G] [Fintype G] {Pl0 T0 Pl0' T0' : Type} {A : FamIn X.toD7.what₂.LL G Pl0 T0 X.toD7.R.m}
    {A' : FamIn X'.toD7.what₂.LL G Pl0' T0' X'.toD7.R.m} (T : CoreJ X.toD7) [Algebra T.Q.c.F X.toD7.what₂.LL]
    (T' : CoreJ X'.toD7) [alg' : Algebra T'.Q.c.F X'.toD7.what₂.LL] (R : RealDat X.toD7 A T.Q.c.F) (R' : RealDat X'.toD7 A' T'.Q.c.F)
    (eH : HEq T'.Q.H T.Q.H) (el : HEq T'.Q.l T.Q.l) (ec : HEq T'.Q.c T.Q.c) (eD : HEq T'.Q.Dw T.Q.Dw) (eX : HEq T'.Q.Xo T.Q.Xo)
    (ex : HEq T'.x₀ T.x₀) (eι : HEq T'.iota T.iota) (ePg : HEq R'.Pg R.Pg) (eβV : HEq R'.βV R.βV) (eβW : HEq R'.βW R.βW)
    (eG : HEq R'.eG R.eG) (emu : HEq R'.C.mu0 R.C.mu0) (eeta : HEq R'.C.eta R.C.eta)
    {κ : ∀ i : Fin X.toD7.R.m, WeightFamilies.Wt X.toD7 ((i : ℕ) + 1)} {v₀ : ∀ (i : Fin X.toD7.R.m) (σ : X.toD7.what₂.LL →+* ℂ), (R.MW i σ).Vec}
    {κ' : ∀ i : Fin X'.toD7.R.m, WeightFamilies.Wt X'.toD7 ((i : ℕ) + 1)}
    {v₀' : ∀ (i : Fin X'.toD7.R.m) (σ : X'.toD7.what₂.LL →+* ℂ), (R'.MW i σ).Vec}
    (hL : R.toLevCh.Is A.μ0) (hV : R.models_HV) (hκ : KapIs κ) (hL' : R'.toLevCh.Is A'.μ0) (hM' : R'.IsModels) (hF' : R'.fam_tie)
    (ht' : TieIn T' R' κ' v₀') (i : Fin X.toD7.R.m) (i' : Fin X'.toD7.R.m) (hi : (i : ℕ) = i')
    (eW : HEq (R'.cV i').W (R.cV i).W) (en : HEq (R'.cV i').nW (R.cV i).nW) (ei : HEq (R'.cV i').iW (R.cV i).iW)
    (O : OMDat T.toCore R i Unit (fun _ => A.μ0)) (hOF : O.c'.F = X.toD7.what₂.embLL.toRatAlgHom.fieldRange)
    (hO : O.Pins (κ i) (v₀ i (sg0 X.toD7 A)) (iotaW T i) (T.x₀ ((i : ℕ) + 1) O.s0)) (P : Prop)
    (hc : ∀ c0L, CoefFam R c0L → P ∨ ∃ c0L', CoefFam R' c0L' ∧
      ∀ (v : VsV X.toD7 i X.toD7.what₂.LL) (v' : VsV X'.toD7 i' X'.toD7.what₂.LL),
        HEq (MvPolynomial.map X'.toD7.what₂.embLL v'.1) (MvPolynomial.map X.toD7.what₂.embLL v.1) → HEq (c0L' i' v') (c0L i v)) :
    ∃ O' : OMDat T'.toCore R' i' Unit (fun _ => A'.μ0), O'.c'.F = X'.toD7.what₂.embLL.toRatAlgHom.fieldRange ∧
      O'.Pins (κ' i') (v₀' i' (sg0 X'.toD7 A')) (iotaW T' i') (T'.x₀ ((i' : ℕ) + 1) O'.s0) ∧
      IsBCOf O' (v₀' i' (sg0 X'.toD7 A')) O (v₀ i (sg0 X.toD7 A)) (κ i) (iotaW T i) (T.x₀ ((i : ℕ) + 1) O.s0) P := by sorry
