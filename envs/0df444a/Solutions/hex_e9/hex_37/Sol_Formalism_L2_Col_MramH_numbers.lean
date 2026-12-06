-- Prove2me | solution 1 for Formalism.L2.Col.MramH_numbers
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:42:47.05472+00:00
-- url     : https://prove2.me/submissions/b1578225-8650-4228-97f3-3682fa80d844

import Mathlib
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_dc.hex_f7.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ClassSumDualGeOfFamily
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_0f.hex_89.Def_Formalism_LocalToGlobal_Columns_RowFormsGood
import Definitions.hex_10.hex_b2.Def_Formalism_LocalToGlobal_Columns_ColFormsInst
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Theorems.hex_b1.hex_2d.Thm_Formalism_L2_Col_GSD_PosH_sub_numbers
import Theorems.hex_85.hex_1d.Thm_Formalism_L2_Col_MramH_good
import Theorems.hex_12.hex_2b.Thm_Formalism_L2_Col_colPosH
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m) (hX : X.Ok)
theorem solution (u : Pr.Word) :
    (MramH W Ch hX u).mu = (withL (Mu0H W Ch hX u) (ramifiedSublattice W Ch u)).mu ∧
    (MramH W Ch hX u).muMax = (withL (Mu0H W Ch hX u) (ramifiedSublattice W Ch u)).muMax ∧
    (MramH W Ch hX u).muMin = (withL (Mu0H W Ch hX u) (ramifiedSublattice W Ch u)).muMin := by
  have h1 := (colPosH W Ch hX u 0).sub_numbers (MfL W Ch u) (MramV W Ch u) (MramL W Ch u) (MramH_good W Ch hX u).2.1
  have h2 : (MramL W Ch u).map ((MramV W Ch u).subtype.restrictScalars (𝓞 X.K)) = ramifiedSublattice W Ch u := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, x.2⟩
    · rintro ⟨hy, hy'⟩
      exact ⟨⟨y, hy'⟩, hy, rfl⟩
  rw [h2] at h1
  exact h1
