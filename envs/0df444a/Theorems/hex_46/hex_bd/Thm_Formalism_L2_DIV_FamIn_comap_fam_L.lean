-- Prove2me | Theorems.hex_46.hex_bd.Thm_Formalism_L2_DIV_FamIn_comap_fam_L
-- name    : Formalism.L2.DIV.FamIn.comap_fam_L
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:15:55.763717+00:00
-- url     : https://prove2.me/theorems/46bda852-402b-5089-b8dc-7657d19ef578
-- title:
--   Fam In: comap fam L
-- statement:
--   The Fam In construction uses the comap fam L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LinksComap.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LinksComap.lean#L18-L19

import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_22.hex_d6.Def_Formalism_LocalToGlobal_Divisibility_ColumnFamilyPlaceCharacterComap
import Definitions.hex_18.hex_03.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksComap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}

theorem Formalism.L2.DIV.FamIn.comap_fam_L {T T' : Type} {m : ℕ} (A : FamIn K G Pl0 T' m) (f : T → T') (t0 : T) (j : Fin m) (t : T) :
    (A.comap f t0).fam.L j t = A.fam.L j (f t) := by sorry
