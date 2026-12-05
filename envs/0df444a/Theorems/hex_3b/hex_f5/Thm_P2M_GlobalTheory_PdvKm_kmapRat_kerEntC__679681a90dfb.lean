-- Prove2me | Theorems.hex_3b.hex_f5.Thm_P2M_GlobalTheory_PdvKm_kmapRat_kerEntC__679681a90dfb
-- name    : P2M_GlobalTheory_PdvKm_kmapRat_kerEntC__679681a90dfb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:01:53.23885+00:00
-- url     : https://prove2.me/theorems/3bf5c1ad-e312-5b40-999b-58ebe549b16a
-- title:
--   P2 M Global Theory Pdv Km kmap Rat ker Ent C  679681a90dfb: P2 M Global Theory Pdv Km kmap Rat ker Ent C  679681a90dfb
-- statement:
--   The P2 M Global Theory Pdv Km kmap Rat ker Ent C  679681a90dfb construction uses the P2 M Global Theory Pdv Km kmap Rat ker Ent C  679681a90dfb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/KernelRationalReferenceTuple.lean#L685-L687
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/KernelRationalReferenceTuple.lean#L685-L687

import Mathlib
import Definitions.hex_d9.hex_02.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_JetsRationalOfKernelRationality
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_3c.hex_87.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_KerEntHyp
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_0f.hex_07.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_KernelRationalReferenceTuple
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.PdvKm
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.MainNotions Formalism.L2.Ker
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : G.Inst D L} {Gl : G.LatInst D} {K : G.Consts} {Y : DivX D} {cX : ExtraC}
  {ex : Extra D L hT Gi Gl K Y cX}

theorem P2M_GlobalTheory_PdvKm_kmapRat_kerEntC__679681a90dfb (t : KerEntTied ex) (P : Examples₂.EntPl D) (B : PlaceMatrixFamily D) (hK : KerEntHyp P t.O B Y ex.tw)
    (he : t.ent = kerEntC P t.O B hK) (hRK : t.RK) : OrbitPlaces.KmapRat t.ent := by sorry

alias «GlobalTheory».«PdvKm».«kmapRat_kerEntC'» := P2M_GlobalTheory_PdvKm_kmapRat_kerEntC__679681a90dfb
