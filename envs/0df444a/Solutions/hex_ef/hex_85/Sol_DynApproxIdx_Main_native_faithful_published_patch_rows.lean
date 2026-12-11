-- Prove2me | solution 1 for DynApproxIdx.Main.native_faithful_published_patch_rows
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T14:54:52.183858+00:00
-- url     : https://prove2.me/submissions/c3a4c0a3-d9fe-4e18-a3a4-4010aa8a4c7c

import Definitions.hex_24.hex_2f.Def_DynApproxIdx_Main_NativeFaithfulPublishedPatchRows
import Theorems.hex_88.hex_d3.Thm_DynApproxIdx_Main_native_faithful_patch_emission_rows

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeFaithfulPublishedPatchRows
open DynApproxIdx.Main.NativeExecutePatchPair
open DynApproxIdx.Main.NativePatchEmission
open DynApproxIdx.Main.NativeFaithfulExtend (vocDec vocName)
open DynApproxIdx.Main.NativeNumericFormation (Pass items)
open DynApproxIdx.Main.NativeReplacementTree (entry)
open DynApproxIdx.Main.NativeFaithfulEntries (leafOK)
open DynApproxIdx.Main.NativePatchEmission (logical)
open DynApproxIdx.Main.NumericParsePass (models spells pack)

theorem solution : DynApproxIdx.Main.NativeFaithfulPublishedPatchRows.Spec := by
  intro bits σ B top words start root e x which w side t L L' g c model nodup spell el eu sideIn pub widthGood sideGood r hr
  have hmodelOut : models (pack t (x.rows e side)).2 L' := by
    simpa [Published, WindowData.rows] using pub.2.2.1
  have hspellOut : spells L' (pack t (x.rows e side)).1 (x.target e) := by
    simpa [Published, WindowData.rows] using pub.2.2.2.1
  have hn : L'.Nodup := hmodelOut.2.1
  have hpre : L <+: L' := pub.2.1
  exact native_faithful_patch_emission_rows e.mode e.side e.lower e.upper x.ids t L x.text e.left e.right L' side w
    model nodup hn hpre spell el eu sideIn hmodelOut (by
      simpa [WindowData.rows, WindowData.target] using hspellOut) widthGood sideGood r (by simpa [WindowData.rows] using hr)
