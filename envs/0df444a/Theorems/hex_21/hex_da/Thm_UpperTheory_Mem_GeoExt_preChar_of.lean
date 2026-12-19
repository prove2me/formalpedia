-- Prove2me | Theorems.hex_21.hex_da.Thm_UpperTheory_Mem_GeoExt_preChar_of
-- name    : UpperTheory.Mem.GeoExt.preChar_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T12:55:51.13921+00:00
-- url     : https://prove2.me/theorems/21dac608-ab25-52bd-bb42-10bd4b9d878d
-- title:
--   Geo Ext: pre Char of
-- statement:
--   The Geo Ext construction uses the pre Char of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/SemilinearForms/GeoExtTies.lean#L72-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/SemilinearForms/GeoExtTies.lean#L72-L76

import Mathlib
import Definitions.hex_44.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivLift
import Definitions.hex_31.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadingEqZero
import Definitions.hex_64.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EquivAllEnl
import Definitions.hex_fe.hex_e5.Def_Development_AutomorphicArithmetic_UnitTensorPairings_GeometricActionOverCoefficientExtension
import Definitions.hex_7c.hex_6f.Def_Development_AutomorphicArithmetic_UnitTensorPairings_ThetaLiftDataOverCoefficientExtension
import Definitions.hex_5f.hex_4f.Def_Development_AutomorphicArithmetic_UnitTensorPairings_CuspSectionsOverCoefficientExtension
import Definitions.hex_ab.hex_2e.Def_Development_AutomorphicArithmetic_SemilinearForms_GeoExtTies
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Tr
open Formalism.IndefR.FWT Formalism.L2.Pj Formalism.IndefR.Mult GlobalTheory.RealGeo
set_option maxHeartbeats 4000000
open GlobalTheory.OneMapAll GlobalTheory.AdTh GlobalTheory.Mem.R3.Rw.GeoTies
open UpperTheory UpperTheory.Mem UpperTheory.Mem.GeoExt
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {T : CoreJ D} [Algebra T.Q.c.F D.what₂.LL] {R : RealDat D A T.Q.c.F} {i : Fin D.R.m}

theorem UpperTheory.Mem.GeoExt.preChar_of {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T0 : Type}
    {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T0 D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
    (R : RealDat3 D A3 Ks) (F : Face3 D A3) (hch : R.WeakCharacterisation F) (hEx : R.toRealDat.ExAt) : PreChar R.toRealDat := by sorry
